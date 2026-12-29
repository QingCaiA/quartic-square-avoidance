import Quartic.LongBars
namespace Quartic
open Finset Growth Exchange
namespace Comb

variable {n k : ℕ} {F : Edge (V n) → Label n}

noncomputable def allBars (n : ℕ) : Finset (Part (V n)) := by
  classical exact univ.image (bars (n := n))

theorem all_mem {M : Part (V n)} : M ∈ allBars n ↔ ∃ i, M = bars i := by
  classical
  unfold allBars
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨i,e.symm⟩
  rintro ⟨i,rfl⟩
  exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem count_all (n : ℕ) : (allBars n).card = n+1 := by
  classical
  unfold allBars
  exact (card_image_of_injective _ (bars_inj (n := n))).trans (card_univ.trans (Fintype.card_fin _))

theorem actual_clique (f : Encoded F) :
    allBars n ⊆ parts graph F ∧
    ∀ M ∈ allBars n, ∀ N ∈ allBars n, Over support M N := by
  constructor
  · intro M h
    obtain ⟨i,rfl⟩ := all_mem.mp h
    exact included f i
  intro M h N w
  obtain ⟨i,rfl⟩ := all_mem.mp h
  obtain ⟨j,rfl⟩ := all_mem.mp w
  exact contact i j

theorem too_many (n : ℕ) : ¬Paint support (allBars n) n := by
  rintro ⟨f,h⟩
  have inj : Function.Injective (fun i : Fin (n+1) => f (bars i)) := by
    intro i j e
    by_contra ne
    exact h _ (all_mem.mpr ⟨i,rfl⟩) _ (all_mem.mpr ⟨j,rfl⟩)
      (fun p => ne (bars_inj p)) (contact i j) e
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at this
  omega

private theorem small {X Y : Type} (U : X → Finset Y) (S : Finset X) (pos : 0 < n)
    (l : S.card ≤ n) : Paint U S n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,pos⟩,by simp⟩
  | @insert a S fresh ih =>
    rw [card_insert_of_not_mem fresh] at l
    obtain ⟨f,c⟩ := ih (by omega)
    have lt : (S.image f).card < (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨x,_,miss⟩ := not_subset.mp (show ¬(univ : Finset (Fin n)) ⊆ S.image f from
      fun u => (not_le_of_gt lt) (card_le_card u))
    refine ⟨fun i => if i = a then x else f i,?_⟩
    intro i m j h ne o
    rw [mem_insert] at m h
    dsimp only
    split <;> split
    · exact (ne (by subst_vars; rfl)).elim
    · rename_i e t
      exact fun z => miss (mem_image.mpr ⟨_,h.resolve_left t,z.symm⟩)
    · rename_i e t
      exact fun z => miss (mem_image.mpr ⟨_,m.resolve_left e,z⟩)
    · rename_i e t
      exact c _ (m.resolve_left e) _ (h.resolve_left t) ne o

theorem old_obstruction (f : Encoded F) (len : 2*(4*k+1) ≤ n) :
    Family graph k n (allBars n) := by
  have h := (actual_clique f).1
  refine ⟨⟨too_many n,?_⟩,by rw [count_all]; omega,
    fun _ m _ j => (part_on (h m) j).1, fun _ m => part_match f.2 (h m),
    fun _ m _ j => part_disjoint (h m) (h j),?_,
    fun _ i => support_joined simple (fun {_ _} p => p) (h i),?_⟩
  · intro T t
    have p := card_lt_card t
    rw [count_all] at p
    exact small _ _ (by omega) (by omega)
  · intro M m
    obtain ⟨i,rfl⟩ := all_mem.mp m
    rw [bar_count]
    omega
  intro M m e j
  obtain ⟨i,rfl⟩ := all_mem.mp m
  exact ends len i e j

/-- The old obstruction and even actual parts can be present at arbitrary
scales in spite of a uniform palette. The direction-sensitive test rejects
every possible tip. -/
theorem distinction (hk : 1 ≤ k) (len : 2*(4*k+1) ≤ n) :
    let g := graph (n := n)
    Simple g ∧ AtMost g 4 ∧ Free g (budget 1 1) ∧
    (∃ F : Edge (V n) → Label n, Encoded F ∧ Parallel g (Reach (Hop g F)) ∧
      allBars n ⊆ parts g F ∧ Family g k n (allBars n) ∧
      (∀ M ∈ allBars n, ∀ N ∈ allBars n, Over support M N)) ∧
    (∀ w, OrderedBags g (Tip g k) w → n < 4*w) ∧
    (∀ j, 1 ≤ j → ∀ x, ¬StrongTip g k j x) := by
  obtain ⟨F,h⟩ := coded (n := n)
  have a := old_obstruction h len
  have p := actual_clique h
  exact ⟨simple,bound,compressed,⟨F,h,both h,p.1,a,p.2⟩,
    fun _ w => a.width simple bound (by omega) a.tips w,fun _ hj => no_tip hk hj⟩

end Comb
end Quartic

