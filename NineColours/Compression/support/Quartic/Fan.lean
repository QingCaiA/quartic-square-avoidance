import Quartic.Base

namespace Quartic.Fan
open Finset
variable {V : Type} {g : V → V → Prop} {x i j p r a b : V} {q : ℕ}

def dropAt (g : V → V → Prop) (x : V) (a b : V) := g a b ∧ a ≠ x ∧ b ≠ x

/-- Only the two uniqueness conditions on squares through x are needed. -/
structure Hub (g : V → V → Prop) (x : V) : Prop where
  simple : Simple g
  tri : ∀ ⦃i j⦄, g x i → g x j → ¬g i j
  corner : ∀ ⦃i j p r⦄, g x i → g x j → i ≠ j → g i p → g j p → p ≠ x →
    g i r → g j r → r ≠ x → p = r
  other : ∀ ⦃p i j k⦄, p ≠ x → g x i → g i p → g x j → g j p → g x k → g k p →
    i ≠ j → i ≠ k → j = k

structure Wing (g : V → V → Prop) (x i j p : V) : Prop where
  left : g x i
  right : g x j
  first : g i p
  second : g j p
  ne : i ≠ j
  out : p ≠ x

theorem Wing.rev (h : Wing g x i j p) : Wing g x j i p :=
  ⟨h.right,h.left,h.second,h.first,h.ne.symm,h.out⟩

theorem away (s : Simple g) (h : g x i) : i ≠ x := fun e => s.1 x (e ▸ h)

variable {K : V → V → Prop} {A : V → Prop} {c : V → V → Fin q} {d : V → Fin q}

/-- K records a witness pair on every retained square. -/
structure Kept (g : V → V → Prop) (x : V) (c : V → V → Fin q) (K : V → V → Prop) : Prop where
  proper : Proper (dropAt g x) c
  sym : ∀ ⦃a b⦄, K a b → K b a
  sub : ∀ ⦃a b⦄, K a b → dropAt g x a b
  witness : ∀ ⦃a b u v⦄, dropAt g x a b → dropAt g x b u → dropAt g x u v →
    dropAt g x v a → a ≠ u → b ≠ v →
    (K a b ∧ K u v ∧ c a b = c u v) ∨ (K b u ∧ K v a ∧ c b u = c v a)

/-- A is the set of spokes prescribed an old colour d. -/
structure Ready (g : V → V → Prop) (x : V) (c : V → V → Fin q)
    (K : V → V → Prop) (A : V → Prop) (d : V → Fin q) : Prop where
  diff : ∀ ⦃i j⦄, g x i → g x j → A i → A j → d i = d j → i = j
  source : ∀ ⦃i⦄, g x i → A i → ∃ j p, g x j ∧ dropAt g x j p ∧ d i = c j p
  avoid : ∀ ⦃i p⦄, g x i → A i → dropAt g x i p → d i ≠ c i p
  cover : ∀ ⦃i j p⦄, Wing g x i j p →
    (¬A i ∧ ¬K j p) ∨ (¬A j ∧ ¬K i p) ∨
    (A i ∧ K j p ∧ d i = c j p) ∨ (A j ∧ K i p ∧ d j = c i p)

structure Palette (g : V → V → Prop) (x : V) (c : V → V → Fin q) (f : V → Fin q) : Prop where
  inj : ∀ ⦃i j⦄, g x i → g x j → f i = f j → i = j
  near : ∀ ⦃i j p⦄, g x i → g x j → dropAt g x j p → f i ≠ c j p
  far : ∀ ⦃i p a⦄, g x i → g i p → p ≠ x → dropAt g x p a → f i ≠ c p a

theorem assign (L : V → Finset (Fin q)) (S : Finset V) (bound : S.card ≤ 4)
    (lim : ∀ i ∈ S, (L i).card ≤ 21) (hq : 25 ≤ q) :
    ∃ f : V → Fin q, (∀ i ∈ S, f i ∉ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp,by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at bound
    obtain ⟨f,u,v⟩ := ih (by omega) (fun j h => lim j (mem_insert_of_mem h))
    obtain ⟨a,k⟩ : ∃ a, a ∉ L i ∪ S.image f := by
      by_contra! no
      have m := card_le_card (show (univ : Finset (Fin q)) ⊆ L i ∪ S.image f from fun t _ => no t)
      rw [card_univ,Fintype.card_fin] at m
      have := (card_union_le (L i) (S.image f)).trans (Nat.add_le_add_left card_image_le _)
      have := lim i (mem_insert_self _ _)
      omega
    have ne (j) (h : j ∈ S) : a ≠ f j :=
      fun e => k (mem_union_right _ (mem_image.mpr ⟨j,h,e.symm⟩))
    refine ⟨fun j => if j = i then a else f j,?_,?_⟩
    · intro j h
      dsimp only
      rcases mem_insert.mp h with rfl|l
      · simp only [if_true]; exact fun e => k (mem_union_left _ e)
      rw [if_neg (show j ≠ i from fun e => hi (e ▸ l))]
      exact u j l
    intro j l t w z
    dsimp only at z
    split at z <;> split at z
    · exact ‹j = i›.trans ‹t = i›.symm
    · exact (ne t ((mem_insert.mp w).resolve_left ‹t ≠ i›) z).elim
    · exact (ne j ((mem_insert.mp l).resolve_left ‹j ≠ i›) z.symm).elim
    exact v j ((mem_insert.mp l).resolve_left ‹j ≠ i›) t ((mem_insert.mp w).resolve_left ‹t ≠ i›) z

theorem union3 {I T : Type} [DecidableEq T] (S : Finset I) (f : I → Finset T)
    (b : ∀ i ∈ S, (f i).card ≤ 3) : (S.biUnion f).card ≤ 3*S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi,show (insert i S).biUnion f = f i ∪ S.biUnion f from by
      ext a
      simp]
    have := ih fun j h => b j (mem_insert_of_mem h)
    have := b i (mem_insert_self _ _)
    have := card_union_le (f i) (S.biUnion f)
    omega

theorem palette [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hc : Proper (dropAt g x) c)
    (hq : 25 ≤ q) : ∃ f, Palette g x c f := by
  classical
  let N (u : V) := univ.filter (g u)
  have mem {u v} : v ∈ N u ↔ g u v := by simp [N]
  have size (u) : (N u).card ≤ 4 := deg u _ fun _ m => mem.mp m
  have rem {u v} (e : g u v) : ((N u).erase v).card ≤ 3 := by
    rw [card_erase_of_mem (mem.mpr e)]; have := size u; omega
  let B := (N x).biUnion fun j => ((N j).erase x).image (c j)
  let C (i : V) := ((N i).erase x).biUnion fun p => ((N p).erase i).image (c p)
  have cardB : B.card ≤ 12 := by
    refine le_trans (union3 _ _ fun j t => card_image_le.trans (rem (h.simple.2 _ _ (mem.mp t)))) ?_
    have := size x; omega
  have cardC (i) (m : i ∈ N x) : (C i).card ≤ 9 := by
    refine le_trans (union3 _ _ fun p t => card_image_le.trans
      (rem (h.simple.2 _ _ (mem.mp (mem_of_mem_erase t))))) ?_
    have := rem (h.simple.2 _ _ (mem.mp m)); omega
  obtain ⟨f,a,b⟩ := assign (fun i => B ∪ C i) (N x) (size x)
    (fun i t => (card_union_le _ _).trans (Nat.add_le_add cardB (cardC i t))) hq
  have near : ∀ ⦃i j p⦄, g x i → g x j → dropAt g x j p → f i ≠ c j p := by
    intro i j p l w t z
    exact a i (mem.mpr l) (mem_union_left _ (mem_biUnion.mpr
      ⟨j,mem.mpr w,mem_image.mpr ⟨p,mem_erase.mpr ⟨t.2.2,mem.mpr t.1⟩,z.symm⟩⟩))
  refine ⟨f,fun {_ _} s t => b _ (mem.mpr s) _ (mem.mpr t),near,?_⟩
  intro i p j l w n t z
  by_cases eq : j = i
  · subst j
    exact near l l ⟨w,away h.simple l,n⟩ (z.trans (hc.sym t))
  exact a i (mem.mpr l) (mem_union_right _ (mem_biUnion.mpr
    ⟨p,mem_erase.mpr ⟨n,mem.mpr w⟩,mem_image.mpr ⟨j,mem_erase.mpr ⟨eq,mem.mpr t.1⟩,z.symm⟩⟩))

end Quartic.Fan
