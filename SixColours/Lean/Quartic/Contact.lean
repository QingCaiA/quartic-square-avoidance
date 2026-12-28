import Quartic.Witness

namespace Quartic
open Finset

variable {V I : Type} {q w : ℕ} {A : Finset I} {U : I → Finset V}

/-- Colouring an intersection graph. Only the listed sets are constrained. -/
def Paint (U : I → Finset V) (A : Finset I) (q : ℕ) :=
  ∃ f : I → Fin q, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Over U i j → f i ≠ f j

def Tight (U : I → Finset V) (A : Finset I) (q : ℕ) :=
  ¬ Paint U A q ∧ ∀ B : Finset I, B ⊂ A → Paint U B q

theorem trim (no : ¬Paint U A q) : ∃ B ⊆ A, Tight U B q := by
  classical
  let C := A.powerset.filter (fun B => ¬Paint U B q)
  obtain ⟨B,m,t⟩ := exists_min_image C card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩⟩
  obtain ⟨e,h⟩ := mem_filter.mp m
  have sub := mem_powerset.mp e
  refine ⟨B,sub,h,?_⟩
  intro D p
  by_contra n
  exact (not_le_of_gt (card_lt_card p)) (t D (mem_filter.mpr
    ⟨mem_powerset.mpr (p.1.trans sub),n⟩))

theorem Tight.some (u : Tight U A q) (pos : 0 < q) : A.Nonempty := by
  by_contra h
  apply u.1
  exact ⟨fun _ => ⟨0,pos⟩,fun i m => False.elim (h ⟨i,m⟩)⟩

theorem Tight.pressure (u : Tight U A q) {i : I} (hi : i ∈ A) (B : Finset I)
    (cov : ∀ j ∈ A, i ≠ j → Over U i j → j ∈ B) : q ≤ B.card := by
  classical
  by_contra h
  obtain ⟨f,p⟩ := u.2 _ (erase_ssubset hi)
  have lt : (B.image f).card < (univ : Finset (Fin q)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨x,_,out⟩ := not_subset.mp
    (show ¬(univ : Finset (Fin q)) ⊆ B.image f from fun k => (not_le_of_gt lt) (card_le_card k))
  have fresh {j : I} (m : j ∈ A) (ne : i ≠ j) (o : Over U i j) : f j ≠ x :=
    fun eq => out (mem_image.mpr ⟨j,cov j m ne o,eq⟩)
  apply u.1
  refine ⟨fun j => if j = i then x else f j,?_⟩
  intro j m k l ne o
  by_cases b : j = i
  · subst j
    simpa only [if_pos rfl,if_neg ne.symm] using (fresh l ne o).symm
  by_cases c : k = i
  · subst k
    simpa only [if_pos rfl,if_neg ne] using fresh m ne.symm o.sym
  simp only [if_neg b,if_neg c]
  exact p _ (mem_erase.mpr ⟨b,m⟩) _ (mem_erase.mpr ⟨c,l⟩) ne o

theorem Tight.closed (u : Tight U A q) {i : I} (hi : i ∈ A) (B : Finset I)
    (self : i ∈ B) (cov : ∀ j ∈ A, Over U i j → j ∈ B) : q < B.card := by
  classical
  have t := u.pressure hi (B.erase i) (fun j m ne o => mem_erase.mpr ⟨ne.symm,cov j m o⟩)
  rw [card_erase_of_mem self] at t
  have := card_pos.mpr (show B.Nonempty from ⟨i,self⟩)
  omega

theorem Tight.many (u : Tight U A q) (pos : 0 < q) : q < A.card := by
  obtain ⟨_,m⟩ := u.some pos
  exact u.closed m A m fun _ h _ => h

/-- A connected set, in cut form. -/
def Joined (g : V → V → Prop) (S : Finset V) :=
  ∀ P : V → Prop, (∃ x ∈ S, P x) →
    (∀ x ∈ S, ∀ y ∈ S, g x y → P x → P y) → ∀ y ∈ S, P y

/-- Elimination certificate. R may be taken to be the remaining component
of x when eliminating larger ranks first. B covers x, tied vertices of R
and every neighbour of R in W outside R. -/
def OrderedBags (g : V → V → Prop) (W : V → Prop) (w : ℕ) :=
  ∃ rank : V → ℕ, ∀ x, W x → ∃ (R : V → Prop) (B : Finset V),
    R x ∧ B.card ≤ w ∧ (∀ y, R y → rank y ≤ rank x → y ∈ B) ∧
    (∀ z, R z → W z → ∀ y, W y → g z y → ¬R y → y ∈ B) ∧
    (∀ z, R z → W z → ∀ y, W y → g z y → rank x ≤ rank y → R y)

variable {g : V → V → Prop} {W : V → Prop}

/-- All neighbours of some member of a tight intersection family must
meet a common small bag. -/
theorem bag_meet (ord : OrderedBags g W w) (pos : 0 < q) (u : Tight U A q)
    (nz : ∀ i ∈ A, (U i).Nonempty) (inW : ∀ i ∈ A, ∀ x ∈ U i, W x)
    (conn : ∀ i ∈ A, Joined g (U i)) :
    ∃ i ∈ A, ∃ B : Finset V, B.card ≤ w ∧
      (∀ j ∈ A, Over U i j → ∃ x ∈ U j, x ∈ B) := by
  classical
  obtain ⟨rank,ord⟩ := ord
  obtain ⟨i0,h0⟩ := u.some pos
  obtain ⟨x0,_⟩ := nz i0 h0
  letI : Nonempty V := ⟨x0⟩
  choose! root mem first using fun i m => exists_min_image (U i) rank (nz i m)
  obtain ⟨i,hi,last⟩ := exists_max_image A (fun j => rank (root j)) ⟨i0,h0⟩
  obtain ⟨R,B,hx,sz,tie,cut,step⟩ := ord _ (inW i hi _ (mem i hi))
  have inside := conn i hi R ⟨_,mem i hi,hx⟩ fun z hz y hy e rz =>
    step z rz (inW i hi z hz) y (inW i hi y hy) e (first i hi _ hy)
  refine ⟨i,hi,B,sz,?_⟩
  rintro j m ⟨x,xi,xj⟩
  by_contra miss
  have under := conn j m R ⟨x,xj,inside _ xi⟩ (by
    intro z hz y hy e rz
    by_contra out
    exact miss ⟨y,hy,cut z rz (inW j m z hz) y (inW j m y hy) e out⟩)
  exact miss ⟨_,mem j m,tie _ (under _ (mem j m)) (last j m)⟩

end Quartic

