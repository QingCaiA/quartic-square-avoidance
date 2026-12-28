import Quartic.TubeInk
namespace Quartic
open Finset
namespace Tube
variable {n k : ℕ}

noncomputable def ladder (n : ℕ) : Strip (Adj (n := n)) n where
  v i b := (col n i,if b then 1 else 0)
  inj := by
    intro i j a b il iu jl ju e
    obtain ⟨h,t⟩ := Prod.mk.inj e
    have p := val il iu
    have r := val jl ju
    rw [h] at p
    exact ⟨by omega,by cases a <;> cases b <;> first | rfl | exact absurd t (by decide)⟩
  rung := fun _ _ _ => .inl ⟨rfl,by change (0 : Fin 3) ≠ 1; decide⟩
  rail := by
    intro i l u b
    have p := val (n := n) (i := i) l (by omega)
    have t := val (n := n) (i := i+1) (by omega) (by omega)
    exact .inr ⟨rfl,.inl (by simp only; omega)⟩

theorem hot_at {x : Point n} (l : 0 < x.1.val) (h : x.1.val < n) :
    ¬LowAt Adj x := by
  classical
  intro lo
  have a := interior l h
  unfold localDeg at a
  have m := lo (univ.filter (Adj x)) fun _ b => (mem_filter.mp b).2
  omega

theorem frequent : Frequent (ladder n) := by
  intro t l h
  have p := val (n := n) (i := t+1) (by omega) (by omega)
  have lo : 0 < (col n (t+1)).val := by omega
  have hi : (col n (t+1)).val < n := by omega
  exact ⟨t+1,by omega,by omega,false,(ladder n).v (t+1) true,
    (ladder n).rung _ (by omega) (by omega),hot_at lo hi,hot_at lo hi⟩

theorem full : (univ : Finset (Point n)) ⊆ hood Adj (ladder n).points := by
  intro x _
  have h := (ladder n).contains_points (x.1.val : ℤ) (by omega) (by omega) false
  have m : (ladder n).v x.1.val false = (x.1,0) := by
    apply Prod.ext
    · exact Fin.ext (by
        have i := val (n := n) (i := x.1.val) (by omega) (by omega)
        change (col n _).val = x.1.val
        omega)
    rfl
  rw [m] at h
  by_cases p : x.2 = 0
  · exact seed_in _ _ (show x ∈ (ladder n).points from (show x = (x.1,0) from
      Prod.ext rfl p).symm ▸ h)
  exact next_in h (.inl ⟨rfl,Ne.symm p⟩ : Adj (x.1,0) x)

theorem total : 4*(univ : Finset (Point n)).card ≤
    volume (Adj (n := n)) univ + 24 := by
  let e : Fin (n+1) := ⟨n,by omega⟩
  let B := slice (0 : Fin (n+1)) ∪ slice e
  have b := card_union_le (slice (0 : Fin (n+1))) (slice e)
  rw [three,three] at b
  change B.card ≤ 3+3 at b
  have hi : ∑ _x ∈ univ \ B, (4 : ℕ) ≤ ∑ x ∈ univ \ B, localDeg Adj univ x := by
    apply sum_le_sum
    intro x hx
    have t := (mem_sdiff.mp hx).2
    unfold B at t
    rw [mem_union,on,on] at t
    have z : x.1.val ≠ 0 := fun h => t (.inl (Fin.ext h))
    have w : x.1.val ≠ n := fun h => t (.inr (Fin.ext h))
    exact interior (by omega) (by omega)
  have mul (i : ℕ) : i • (4 : ℕ) = i*4 := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul,ih,Nat.succ_mul]
  rw [sum_const,mul,card_sdiff (subset_univ B)] at hi
  have up : ∑ x ∈ univ \ B, localDeg Adj univ x ≤ volume Adj (univ : Finset (Point n)) :=
    sum_le_sum_of_subset (sdiff_subset)
  omega

theorem comparison (hk : 2 ≤ k) :
    let n := 4*k+1
    let g := Adj (n := n)
    let L := ladder n
    Simple g ∧ AtMost g 4 ∧ Free g 5 ∧ OrderedBags g (fun _ => True) 6 ∧
    Frequent L ∧ L.points ⊆ univ ∧ 8*k+4 ≤ (univ : Finset (Point n)).card ∧
    115*(univ : Finset (Point n)).card ≤ 38*volume g univ + 156 ∧
    LocalWitness k L ∧
    ¬∃ A, Family g k (palette (4*k)) A := by
  let n := 4*k+1
  have sz : (univ : Finset (Point n)).card = (n+1)*3 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have v := total (n := n)
  have len : n = 4*k+1 := rfl
  refine ⟨simple,at_most,five,bags,frequent,subset_univ _,by omega,by omega,
    ⟨frequent,univ,subset_univ _,full,by omega,by omega,by omega,by omega⟩,?_⟩
  rintro ⟨A,h⟩
  have p := palette_room (k := k) (by omega)
  have large (M : Part (Point n)) (m : M ∈ A) : 8*k+4 < M.card := by
    have := h.size M m
    omega
  have pos : 0 < palette (4*k) := by omega
  obtain ⟨M,i⟩ := h.hard.some pos
  have b := support_size simple h i
  have t := card_le_card (subset_univ (support M))
  have := large M i
  omega
end Tube
end Quartic

