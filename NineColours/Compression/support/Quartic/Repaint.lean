import Quartic.Tracks
namespace Quartic.Patch
open Finset

variable {V : Type} [Fintype V] {g : V → V → Prop} {q b : ℕ}

abbrev Tone (q : ℕ) := Fin q ⊕ ℕ

def Old (a : Tone q) := ∃ c, a = Sum.inl c

def Bounded (g : V → V → Prop) (t : V → V → Tone q) (b : ℕ) :=
  ∀ a, ¬Old a → Short g t a b

theorem pack {t : V → V → Tone q} (s : Simple g) (d : AtMost g 4)
    (pr : Proper g t) (short : Bounded g t b) (hq : 4*b+2 < q) :
    ∃ f : Tone q → Fin q, (∀ c, f (.inl c) = c) ∧ Proper g (fun x y => f (t x y)) := by
  classical
  let live (S : Finset (Tone q)) (a : Tone q) := Old a ∨ a ∈ S
  have aux (S : Finset (Tone q)) (h : ∀ a ∈ S, ¬ Old a)
      (used : ∀ a ∈ S, ∃ u v, g u v ∧ t u v = a) :
      ∃ f : Tone q → Fin q, (∀ c, f (.inl c) = c) ∧
      ∀ ⦃x y z⦄, g x y → g x z → live S (t x y) → live S (t x z) →
        f (t x y) = f (t x z) → y = z := by
    induction S using Finset.induction_on with
    | empty =>
      let f : Tone q → Fin q := Sum.elim id (fun _ => ⟨0,by omega⟩)
      refine ⟨f,fun _ => rfl,?_⟩
      intro x y z e l k w eq
      obtain ⟨i,hi⟩ := k.resolve_right (by simp)
      obtain ⟨j,hj⟩ := w.resolve_right (by simp)
      rw [hi,hj] at eq
      have same : i = j := eq
      exact pr.inj e l (by rw [hi,hj,same])
    | @insert a S _ ih =>
      have fresh := h a (mem_insert_self a S)
      obtain ⟨u,v,e,c⟩ := used a (mem_insert_self a S)
      obtain ⟨n,U,tr,lim,allU⟩ := short a fresh e c
      obtain ⟨f,old,ok⟩ := ih (fun i k => h i (mem_insert_of_mem k))
        (fun i k => used i (mem_insert_of_mem k))
      let blocked := (localTags g t U a).image f
      have bd : blocked.card < q := by
        have by' := track_bound (t:=t) s d (fun {_ _} z => pr.sym z) tr
        exact lt_of_le_of_lt (card_image_le.trans by') (by omega)
      obtain ⟨m,hm⟩ : ∃ m, m ∉ blocked := by
        by_contra bad
        have := card_le_card (show univ ⊆ blocked from fun i _ =>
          Classical.byContradiction fun k => bad ⟨i,k⟩)
        rw [card_univ,Fintype.card_fin] at this
        omega
      let f' (i : Tone q) := if i = a then m else f i
      have side {x y z} (p : g x y) (r : g x z) (y' : t x y = a) (z' : t x z ≠ a) :
          f' (t x y) ≠ f' (t x z) := by
        intro eq
        rw [show f' (t x y) = m from if_pos y',show f' (t x z) = f (t x z) from if_neg z'] at eq
        exact hm (mem_image.mpr ⟨_,local_mem.mpr ⟨z',x,allU p y',z,r,rfl⟩,eq.symm⟩)
      have keep {i} (n' : i ≠ a) (k : live (insert a S) i) : live S i :=
        k.imp_right fun w => (mem_insert.mp w).resolve_left n'
      refine ⟨f',?_,?_⟩
      · intro i
        exact (if_neg (show (Sum.inl i : Tone q) ≠ a from fun he => fresh ⟨i,he.symm⟩)).trans (old i)
      intro x y z p r k w eq
      by_cases y' : t x y = a <;> by_cases z' : t x z = a
      · exact pr.inj p r (y'.trans z'.symm)
      · exact (side p r y' z' eq).elim
      · exact (side r p z' y' eq.symm).elim
      rw [show f' (t x y) = f (t x y) from if_neg y',
        show f' (t x z) = f (t x z) from if_neg z'] at eq
      exact ok p r (keep y' k) (keep z' w) eq
  let S := ((univ : Finset (V × V)).filter (fun p => g p.1 p.2 ∧ ¬Old (t p.1 p.2))).image
    (fun p => t p.1 p.2)
  have mem {a} : a ∈ S ↔ ¬Old a ∧ ∃ u v, g u v ∧ t u v = a := by
    constructor
    · intro m
      obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp m
      exact ⟨(mem_filter.mp h).2.2,u,v,(mem_filter.mp h).2.1,rfl⟩
    rintro ⟨h,u,v,k,rfl⟩
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,k,h⟩,rfl⟩
  obtain ⟨f,keep,ok⟩ := aux S (fun _ m => (mem.mp m).1) (fun _ m => (mem.mp m).2)
  have all {x y} (h : g x y) : live S (t x y) := or_iff_not_imp_left.mpr fun n =>
    mem.mpr ⟨n,x,y,h,rfl⟩
  exact ⟨f,keep,fun e => congrArg f (pr.sym e),fun e r => ok e r (all e) (all r)⟩

theorem repaint {t : V → V → Tone q} (s : Simple g) (d : AtMost g 4)
    (pr : Proper g t) (safe : Safe g t) (short : Bounded g t b) (hq : 4*b+2 < q) :
    ∃ c : V → V → Fin q, Proper g c ∧ Safe g c ∧
      ∀ ⦃u v i⦄, t u v = .inl i → c u v = i := by
  obtain ⟨f,old,p⟩ := pack s d pr short hq
  refine ⟨_,p,?_,fun {_ _ _} e => (congrArg f e).trans (old _)⟩
  intro x y z w e l u v m n
  exact (safe e l u v m n).imp (congrArg f) (congrArg f)

end Quartic.Patch
