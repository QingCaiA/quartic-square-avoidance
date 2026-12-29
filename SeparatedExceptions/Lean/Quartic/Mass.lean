import Quartic.Inside
namespace Quartic
open Finset
namespace Strip
variable {V : Type} {g : V → V → Prop} {n : ℕ} (L : Strip g n)
  {i j k : ℤ} {b c d : Bool} {x y : V}

variable [DecidableEq V] {S T : Finset V} {q : ℕ}

noncomputable def row (b : Bool) := (range (n+1)).image (fun i : ℕ => L.v i b)

noncomputable def points := L.row false ∪ L.row true

theorem row_disjoint : Disjoint (L.row false) (L.row true) := by
  rw [disjoint_left]
  intro z m h
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨j,v,p⟩ := mem_image.mp h
  rw [mem_range] at u v
  exact Bool.noConfusion (L.inj (by omega) (by omega) (by omega) (by omega) p).2

omit [DecidableEq V] in
theorem row_inj (b : Bool) :
    Set.InjOn (fun i : ℕ => L.v i b) ↑(range (n+1)) := by
  intro i u j v p
  have hi := mem_range.mp u
  have hj := mem_range.mp v
  have w := (L.inj (by omega) (by omega) (by omega) (by omega) p).1
  omega

theorem count_points : L.points.card = 2*(n+1) := by
  unfold points
  rw [card_union_of_disjoint L.row_disjoint]
  unfold row
  rw [card_image_of_injOn (L.row_inj _),card_image_of_injOn (L.row_inj _),card_range]
  omega

theorem contains_points : L.Contains L.points := by
  intro i l u b
  have a : L.v i b ∈ L.row b :=
    mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg l]⟩
  cases b
  · exact mem_union_left _ a
  exact mem_union_right _ a

noncomputable def loadAt (g : V → V → Prop) (S : Finset V) (v : ℤ → Bool → V) (i : ℕ) :=
  localDeg g S (v i false) + localDeg g S (v i true)

theorem sum_points (S : Finset V) :
    ∑ z ∈ L.points, localDeg g S z = ∑ i ∈ range (n+1), loadAt g S L.v i := by
  unfold points
  rw [sum_union L.row_disjoint]
  unfold row loadAt
  rw [sum_image (L.row_inj _),sum_image (L.row_inj _),sum_add_distrib]

theorem rim_lower (s : Simple g) (a : L.Contains S) (h : 0 < n) (i : ℕ)
    (m : i = 0 ∨ i = n) : 4 ≤ loadAt g S L.v i := by
  have r (b : Bool) : g (L.v i b) (L.v i (!b)) := by
    have e := L.rung i (by omega) (by omega)
    cases b
    · exact e
    exact s.2 _ _ e
  have each (b : Bool) : 2 ≤ localDeg g S (L.v i b) := by
    have z := a i (by omega) (by omega) (!b)
    rcases m with hi|hi
    · exact two_neighbours z (a ((i : ℤ)+1) (by omega) (by omega) b) (r b)
        (L.rail _ (by omega) (by omega) _) (fun e => by
          have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega)
    have p := L.rail ((i : ℤ)-1) (by omega) (by omega) b
    rw [Int.sub_add_cancel] at p
    exact two_neighbours z (a ((i : ℤ)-1) (by omega) (by omega) b) (r b) (s.2 _ _ p)
      (fun e => by have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega)
  exact Nat.add_le_add (each false) (each true)

theorem middle (s : Simple g) (a : L.Contains S) (i : ℕ) (l : 0 < i) (r : i < n) :
    6 ≤ loadAt g S L.v i :=
  Nat.add_le_add (L.degThree s a (i := i) ⟨by omega,by omega⟩ false).1
    (L.degThree s a (i := i) ⟨by omega,by omega⟩ true).1

variable [Fintype V]
theorem block_gain (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T) (m : Peak g T S)
    (j : ℕ) (r : j+4 < n) : 25 ≤ loadAt g S L.v (j+1) + loadAt g S L.v (j+2) +
      loadAt g S L.v (j+3) + loadAt g S L.v (j+4) := by
  have A : L.Contains S := fun i h k c => m.1 (a i h k c)
  obtain ⟨i,p,t,b,h⟩ := L.boost (i := (j : ℤ)+2) u l a m (by omega) (by omega)
  have hi : 7 ≤ loadAt g S L.v i.toNat := by
    have e := (L.degThree u.1 A (i := i) ⟨by omega,by omega⟩ (!b)).1
    unfold loadAt
    rw [Int.toNat_of_nonneg (by omega)]
    cases b
    · exact Nat.add_le_add h e
    exact Nat.add_le_add e h
  have a1 := L.middle u.1 A (j+1) (by omega) (by omega)
  have a2 := L.middle u.1 A (j+2) (by omega) (by omega)
  have a3 := L.middle u.1 A (j+3) (by omega) (by omega)
  have a4 := L.middle u.1 A (j+4) (by omega) (by omega)
  have range : i.toNat = j+1 ∨ i.toNat = j+2 ∨ i.toNat = j+3 ∨ i.toNat = j+4 := by omega
  rcases range with e|e|e|e <;> rw [e] at hi <;> omega

omit [Fintype V] in
theorem blocks (s : Simple g) (a : L.Contains S) (w k : ℕ) (len : n = 4*k+1)
    (gain : ∀ j : ℕ, j+4 < n → w ≤ loadAt g S L.v (j+1) + loadAt g S L.v (j+2) +
      loadAt g S L.v (j+3) + loadAt g S L.v (j+4)) :
    w*k+8 ≤ ∑ z ∈ L.points, localDeg g S z := by
  have partialSum (d : ℕ) (h : d ≤ k) :
      w*d+4 ≤ ∑ i ∈ range (4*d+1), loadAt g S L.v i := by
    induction d with
    | zero =>
      simpa using L.rim_lower s a (by omega) 0 (.inl rfl)
    | succ d ih =>
      have prev := ih (by omega)
      have b := gain (4*d) (by omega)
      rw [show 4*(d+1)+1 = 4*d+1+1+1+1+1 by omega,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_succ,Nat.mul_succ]
      omega
  rw [sum_points,sum_range_succ]
  have pre := partialSum k le_rfl
  rw [← len] at pre
  have last := L.rim_lower s a (by omega) n (.inr rfl)
  omega

end Strip
end Quartic
