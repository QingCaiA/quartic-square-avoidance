import Quartic.Delete

namespace Quartic
open Finset

variable {V C : Type} {g : V → V → Prop}

def Avoidable (g : V → V → Prop) :=
  ∃ (C : Type) (c : V → V → C), Proper g c ∧ Safe g c

theorem neg_forces : ¬ Forces g ↔ Avoidable g := by
  classical
  simp [Forces,Avoidable]

theorem Free.possible {q : ℕ} (w : Free g q) : Avoidable g := by
  obtain ⟨c,p,s⟩ := w
  exact ⟨_,c,p,s⟩

theorem columns (h : Simple g) (ok : Avoidable g) : NoFour g := by
  classical
  obtain ⟨C,c,p,s⟩ := ok
  intro a b ne S cols
  by_cases empty : S.Nonempty
  · obtain ⟨x,hx⟩ := empty
    let A := S.filter (fun z => c a x = c b z)
    let B := S.filter (fun z => c b x = c a z)
    have la : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨i,j⟩ := mem_filter.mp hu
      obtain ⟨k,l⟩ := mem_filter.mp hv
      exact p.inj (cols u i).2 (cols v k).2 (j.symm.trans l)
    have lb : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨i,j⟩ := mem_filter.mp hu
      obtain ⟨k,l⟩ := mem_filter.mp hv
      exact p.inj (cols u i).1 (cols v k).1 (j.symm.trans l)
    have sub : S ⊆ insert x (A ∪ B) := by
      intro z hz
      by_cases eq : x = z
      · exact mem_insert.mpr (Or.inl eq.symm)
      have q := (cols x hx).square (cols z hz) h ne eq
      rcases s q.a q.b q.c q.d q.e q.f with e|e
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hz,e⟩))
      have w : c b x = c a z := (p.sym q.b).symm.trans (e.trans (p.sym q.d))
      exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hz,w⟩))
    have e := (card_le_card sub).trans (card_insert_le x (A ∪ B))
    have m := card_union_le A B
    omega
  rw [not_nonempty_iff_eq_empty.mp empty]
  simp

/-- The exact decision criterion and a uniform bound on the finite side. -/
theorem classification [Fintype V] (h : Simple g) (deg : AtMost g 4) (cf : CoreFree g) :
    (Avoidable g ↔ NoFour g) ∧ (Free g 13 ↔ NoFour g) ∧
    (Forces g ↔ ¬ NoFour g) := by
  have ok (n : NoFour g) := core_palette (g := g) ⟨h,deg,cf,n⟩
  have e : Avoidable g ↔ NoFour g :=
    ⟨columns h,fun n => (ok n).possible⟩
  exact ⟨e,⟨fun m => columns h m.possible,ok⟩,by rw [← e,← neg_forces,not_not]⟩

/-- Small means at most two distinct neighbours, without a degree oracle. -/
theorem small_iff {a : V} : Small g a ↔
    ∀ U : Finset V, (∀ x ∈ U, g a x) → U.card ≤ 2 := by
  classical
  constructor
  · intro s U k
    apply card_two_of_triples
    intro x i y j z l
    by_cases e : x = y
    · exact Or.inl e
    exact Or.inr ((s (k _ i) (k _ j) (k _ l) e).imp Eq.symm Eq.symm)
  intro s x y z ax ay az d
  by_cases e : z = x
  · exact Or.inl e
  by_cases f : z = y
  · exact Or.inr f
  have k := s {x,y,z} (by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption)
  rw [card_eq_three.mpr ⟨_,_,_,d,Ne.symm e,Ne.symm f,rfl⟩] at k
  omega

theorem enlarge {i j : ℕ} (le : i ≤ j) (w : Free g i) : Free g j := by
  obtain ⟨c,p,s⟩ := w
  let k : Fin i → Fin j := Fin.castLE le
  have inj : Function.Injective k := fun _ _ h =>
    Fin.ext (congrArg (fun z : Fin j => z.val) h)
  refine ⟨fun x y => k (c x y),⟨fun e => congrArg k (p.sym e),
    fun e d eq => p.inj e d (inj eq)⟩,?_⟩
  intro x y z u a b d e l n
  exact (s a b d e l n).imp (congrArg k) (congrArg k)

theorem necessary [Fintype V] (h : Simple g) (deg : AtMost g 4)
    (possible : Avoidable g) (large : ¬ Free g 15) :
    (∃ x y z w, Quad g x y z w ∧ ¬Small g x ∧ ¬Small g y ∧ ¬Small g z ∧ ¬Small g w) ∧
    (¬NoFan g ∨ ¬Load g 2) := by
  constructor
  · have no : ¬CoreFree g := fun cf =>
      large (enlarge (by decide : 13 ≤ 15) ((classification h deg cf).2.1.mpr (columns h possible)))
    unfold CoreFree at no
    push_neg at no
    exact no
  by_cases f : NoFan g
  · right
    intro l
    exact large (thin_palette h deg f l (by decide))
  exact Or.inl f

end Quartic
