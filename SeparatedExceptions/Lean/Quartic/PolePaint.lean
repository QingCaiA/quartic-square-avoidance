import Quartic.Base

namespace Quartic.B1
open Finset

variable {I : Type} [Fintype I] {R : I → I → Prop}

/-- A three-colouring chosen consistently at vertices with identical
open neighbourhoods, together with a symmetric colour on unordered pairs. -/
structure Swatch (R : I → I → Prop) (p : I → Fin 3) (q : I → I → Fin 3) : Prop where
  diff : ∀ ⦃x y⦄, R x y → p x ≠ p y
  sym : ∀ x y, q x y = q y x
  avoid : ∀ x y, q x y ≠ p x
  via : ∀ ⦃x y z⦄, x ≠ y → R x z → R y z → q x y = p z

omit [Fintype I] in
theorem chooseThree (s : Simple R) (d : AtMost R 2) (A : Finset I) :
    ∃ p : I → Fin 3, ∀ x ∈ A, ∀ y ∈ A, R x y → p x ≠ p y := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p,k⟩ := ih
    let B := S.filter (R i)
    have l : (B.image p).card < (univ : Finset (Fin 3)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (d i _ (fun _ m => (mem_filter.mp m).2))) (by decide)
    obtain ⟨z,_,out⟩ := not_subset.mp
      (show ¬(univ : Finset (Fin 3)) ⊆ B.image p from fun e => (not_le_of_gt l) (card_le_card e))
    have away {y} (m : y ∈ S) (a : R i y) : z ≠ p y :=
      fun e => out (mem_image.mpr ⟨y,mem_filter.mpr ⟨m,a⟩,e.symm⟩)
    refine ⟨fun x => if x = i then z else p x,?_⟩
    intro x m y n a
    rcases mem_insert.mp m with rfl|mx <;> rcases mem_insert.mp n with rfl|ny
    · exact (s.1 _ a).elim
    · simpa only [if_pos rfl,if_neg (show y ≠ x from fun e => hi (e ▸ ny))] using away ny a
    · simpa only [if_pos rfl,if_neg (show x ≠ y from fun e => hi (e ▸ mx))] using
        (away mx (s.2 _ _ a)).symm
    have xi : x ≠ i := fun e => hi (e ▸ mx)
    have yi : y ≠ i := fun e => hi (e ▸ ny)
    simp only [if_neg xi,if_neg yi]
    exact k _ mx _ ny a

theorem swatch_exists (s : Simple R) (d : AtMost R 2) :
    ∃ p q, Swatch R p q := by
  classical
  obtain ⟨f,u⟩ := chooseThree s d univ
  let N := fun x => univ.filter (R x)
  have mem {x y} : y ∈ N x ↔ R x y := by simp [N]
  have bound (x) : (N x).card ≤ 2 := d x _ (fun _ m => mem.mp m)
  have root (A : Finset I) : ∃ c : Fin 3, (∃ x, N x = A) → ∃ x, N x = A ∧ f x = c := by
    by_cases e : ∃ x, N x = A
    · obtain ⟨x,k⟩ := e
      exact ⟨f x,fun _ => ⟨x,k,rfl⟩⟩
    exact ⟨0,fun i => (e i).elim⟩
  choose g w using root
  let p := fun x => g (N x)
  have proper {x y} (i : R x y) : p x ≠ p y := by
    obtain ⟨b,l,t⟩ := w _ ⟨x,rfl⟩
    obtain ⟨c,m,k⟩ := w _ ⟨y,rfl⟩
    have by' : R b y := mem.mp (l.symm ▸ mem.mpr i : y ∈ N b)
    have cb : R c b := mem.mp (m.symm ▸ mem.mpr (s.2 _ _ by') : b ∈ N c)
    unfold p
    rw [← t,← k]
    exact u _ (mem_univ _) _ (mem_univ _) (s.2 _ _ cb)
  have diff (A : Finset I) : A.card ≤ 2 → ∃ c : Fin 3,
      (∀ x ∈ A, c ≠ p x) ∧ ∀ z, N z = A → c = p z := by
    intro h
    by_cases e : ∃ z, N z = A
    · obtain ⟨z,rfl⟩ := e
      exact ⟨p z,fun _ i => proper (mem.mp i),fun _ h => congrArg g h.symm⟩
    · have l : ¬(univ : Finset (Fin 3)) ⊆ A.image p := by
        intro k
        have w := (card_le_card k).trans (card_image_le.trans h)
        rw [card_univ,Fintype.card_fin] at w
        omega
      obtain ⟨c,_,m⟩ := not_subset.mp l
      exact ⟨c,fun x i j => m (mem_image.mpr ⟨x,i,j.symm⟩),fun z i => (e ⟨z,i⟩).elim⟩
  have ex (A : Finset I) : ∃ c : Fin 3, A.card ≤ 2 →
      (∀ x ∈ A, c ≠ p x) ∧ ∀ z, N z = A → c = p z := by
    by_cases h : A.card ≤ 2
    · obtain ⟨c,k⟩ := diff A h
      exact ⟨c,fun _ => k⟩
    exact ⟨0,fun k => (h k).elim⟩
  choose q spec using ex
  refine ⟨p,fun x y => q {x,y},fun {_ _} => proper,fun x y => congrArg q (Finset.pair_comm x y),
    fun x y => (spec _ card_le_two).1 _ (mem_insert_self x {y}),?_⟩
  intro x y z ne i j
  apply (spec _ card_le_two).2
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem.mpr (s.2 _ _ i))
    (singleton_subset_iff.mpr (mem.mpr (s.2 _ _ j))))
  rw [card_pair ne]
  exact bound z

end Quartic.B1
