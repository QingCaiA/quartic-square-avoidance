import Quartic.Collar

namespace Quartic
open Finset

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {T S A : Finset V} {q : ℕ}

omit [DecidableEq V] in
private theorem copies_one (n : ℕ) : n • (1 : ℕ) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,ih]

omit [DecidableEq V] in
theorem sum_deg_swap (s : Simple g) (T S : Finset V) :
    ∑ x ∈ T, localDeg g S x = ∑ y ∈ S, localDeg g T y := by
  classical
  have w (x : V) (U : Finset V) :
      localDeg g U x = ∑ y ∈ U, if g x y then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,copies_one]
    rfl
  simp only [w]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [show g y x ↔ g x y from ⟨s.2 _ _,s.2 _ _⟩]

theorem double_cross (s : Simple g) (a : T ⊆ S) :
    2*(∑ x ∈ T, localDeg g S x) ≤ volume g S + volume g T := by
  have e := sum_deg_swap s T S
  have u := sum_sdiff a (f := localDeg g T)
  have v := sum_sdiff a (f := localDeg g S)
  have h : ∑ x ∈ S \ T, localDeg g T x ≤ ∑ x ∈ S \ T, localDeg g S x :=
    sum_le_sum fun x _ => deg_sub a g x
  unfold volume
  omega

variable [Fintype V]

/-- For every intermediate set that has not yet filled the neighbourhood,
some missing point can be added with at least two neighbours already in place. -/
theorem expand_step (u : Critical g q) (hq : 6*T.card < q)
    (inc : T ⊆ S) (low : ∀ x ∈ T, localDeg g T x ≤ 2 → nbr g x ⊆ S)
    (miss : ¬ hood g T ⊆ S) :
    ∃ x ∈ hood g T, x ∉ S ∧ 2 ≤ localDeg g S x := by
  by_contra none
  apply miss
  apply cover_hood u hq inc
  · intro x y r
    by_contra z
    exact r.2.1 (low x r.1 (by omega) (adj.mpr r.2.2))
  intro x m o
  exact Nat.le_of_not_lt fun k => none ⟨x,m,o,k⟩

theorem expand_all (u : Critical g q) (hq : 6*T.card < q)
    (inc : T ⊆ S) (sub : S ⊆ hood g T)
    (low : ∀ x ∈ T, localDeg g T x ≤ 2 → nbr g x ⊆ S) :
    volume g S + 4*(hood g T).card ≤ volume g (hood g T) + 4*S.card := by
  suffices w : ∀ n : ℕ, ∀ B : Finset V, B ⊆ hood g T → S ⊆ B →
      (hood g T).card ≤ n + B.card →
      volume g B + 4*(hood g T).card ≤ volume g (hood g T) + 4*B.card from
    w _ S sub (Subset.refl _) (Nat.le_add_right _ _)
  intro n
  induction n with
  | zero =>
    intro B b _ m
    rw [zero_add] at m
    rw [eq_of_subset_of_card_le b m]
  | succ n ih =>
    intro B b h m
    by_cases f : hood g T ⊆ B
    · rw [Subset.antisymm b f]
    obtain ⟨x,hx,ox,gx⟩ := expand_step u hq (inc.trans h)
      (fun j k a => (low j k a).trans h) f
    have c := card_insert_of_not_mem ox
    have p := ih (insert x B) (insert_subset hx b) (h.trans (subset_insert _ _)) (by omega)
    rw [volume_insert u.1 ox,c] at p
    omega

theorem hood_mono (g : V → V → Prop) (a : A ⊆ T) : hood g A ⊆ hood g T :=
  union_subset_union a (biUnion_subset_biUnion_of_subset_left _ a)

/-- Neighbourhood inequality with a specified exceptional set A. -/
theorem expansion (u : Critical g q) (hq : 6*T.card < q) (a : A ⊆ T)
    (low : ∀ x ∈ T, localDeg g T x ≤ 2 → x ∈ A) :
    volume g T + 4*(hood g T).card ≤ volume g (hood g T) + 4*T.card + 8*A.card := by
  let B := T ∪ A.biUnion (nbr g)
  have inc : T ⊆ B := subset_union_left
  have sub : B ⊆ hood g T :=
    union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ a)
  have c := expand_all u hq inc sub (fun x m j y h =>
    mem_union_right _ (mem_biUnion.mpr ⟨_,low x m j,h⟩))
  have sz : B.card ≤ T.card + A.card * 4 :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul A (nbr g) 4 fun x _ =>
        u.2.1 x _ fun _ k => adj.mp k) _)
  have pos : ∑ _x ∈ B \ T, (1 : ℕ) ≤ ∑ x ∈ B \ T, localDeg g T x := by
    apply sum_le_sum
    intro x k
    obtain ⟨v,l,r⟩ := mem_biUnion.mp ((mem_union.mp (mem_sdiff.mp k).1).resolve_left
      (mem_sdiff.mp k).2)
    exact first_neighbour (a l) (u.1.2 _ _ (adj.mp r))
  rw [sum_const,copies_one,card_sdiff inc] at pos
  have y := sum_sdiff inc (f := localDeg g T)
  have p := double_cross u.1 inc
  rw [sum_deg_swap u.1] at p
  unfold volume at *
  omega

/-- With no exceptions this says the total degree deficit cannot grow. -/
theorem minimum_three (u : Critical g q) (hq : 6*T.card < q)
    (hi : ∀ x ∈ T, 3 ≤ localDeg g T x) :
    volume g T + 4*(hood g T).card ≤ volume g (hood g T) + 4*T.card := by
  simpa using expansion u hq (empty_subset T)
    (fun x m l => False.elim (by have := hi x m; omega))

end Quartic

