import Quartic.TwoPorts
namespace Quartic
open Finset
namespace Strip

variable {V : Type} {g : V → V → Prop} {n q : ℕ} (L : Strip g n)
  {i : ℤ} {T S : Finset V} [DecidableEq V]

theorem marked (s : Simple g) (a : L.Contains S)
    (il : 0 < i) (ir : i < n) (b : Bool) (h : 4 ≤ localDeg g S (L.v i b)) :
    7 ≤ loadAt g S L.v i.toNat := by
  have e := (L.degThree s a (i := i) ⟨il,ir⟩ (!b)).1
  unfold loadAt
  rw [Int.toNat_of_nonneg (by omega)]
  cases b
  · exact Nat.add_le_add h e
  exact Nat.add_le_add e h

omit [DecidableEq V] in
private theorem gain_four {w : ℕ → ℕ} {j : ℕ}
    (lo : ∀ i, j+1 ≤ i → i ≤ j+4 → 12 ≤ w i)
    (z : (∃ i, j+1 ≤ i ∧ i ≤ j+4 ∧ 14 ≤ w i) ∨
      ∃ i k, j+1 ≤ i ∧ i ≤ j+4 ∧ j+1 ≤ k ∧ k ≤ j+4 ∧ i ≠ k ∧ 13 ≤ w i ∧ 13 ≤ w k) :
    50 ≤ w (j+1) + w (j+2) + w (j+3) + w (j+4) := by
  have l1 := lo (j+1) (by omega) (by omega)
  have l2 := lo (j+2) (by omega) (by omega)
  have l3 := lo (j+3) (by omega) (by omega)
  have l4 := lo (j+4) (by omega) (by omega)
  have idx (i : ℕ) (h : j+1 ≤ i) (t : i ≤ j+4) :
      i = j+1 ∨ i = j+2 ∨ i = j+3 ∨ i = j+4 := by omega
  rcases z with ⟨i,h,t,e⟩|⟨i,k,h,t,p,r,ne,e,f⟩
  · rcases idx i h t with rfl|rfl|rfl|rfl <;> omega
  rcases idx i h t with rfl|rfl|rfl|rfl <;>
    rcases idx k p r with rfl|rfl|rfl|rfl <;> omega

variable [Fintype V]

theorem weighted_four (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T)
    (j : ℕ) (r : j+4 < n) :
    let w := fun i => loadAt g T L.v i + loadAt g (hood g T) L.v i
    50 ≤ w (j+1) + w (j+2) + w (j+3) + w (j+4) := by
  let S := hood g T
  have b : L.Contains S := fun i p h c => seed_in _ _ (a i p h c)
  have left (i : ℕ) (h : j+1 ≤ i) (t : i ≤ j+4) :=
    L.middle u.1 a i (by omega) (by omega)
  have right (i : ℕ) (h : j+1 ≤ i) (t : i ≤ j+4) :=
    L.middle u.1 b i (by omega) (by omega)
  apply gain_four (j := j) (w := fun i => loadAt g T L.v i + loadAt g S L.v i)
  · exact fun i h t => Nat.add_le_add (left i h t) (right i h t)
  have step (k : ℤ) (p : (j : ℤ)+2-1 ≤ k) (h : k ≤ (j : ℤ)+2+2)
      (c : Bool) (x : V) (e : g (L.v k c) x) (o : x ∉ T) :
      13 ≤ loadAt g T L.v k.toNat + loadAt g S L.v k.toNat := by
    have y := (L.degThree u.1 a (i := k) ⟨by omega,by omega⟩ c).1
    have hi : 4 ≤ localDeg g S (L.v k c) := by
      classical
      have sub : insert x (T.filter (g (L.v k c))) ⊆ S.filter (g (L.v k c)) :=
        insert_subset (mem_filter.mpr ⟨next_in (a k (by omega) (by omega) _) e,e⟩)
          (filter_subset_filter _ (seed_in _ _))
      have w := card_le_card sub
      rw [card_insert_of_not_mem (by simp [o])] at w
      unfold localDeg at *
      omega
    exact Nat.add_le_add (left _ (by omega) (by omega))
      (L.marked u.1 b (by omega) (by omega) c hi)
  rcases L.two_ports (i := (j : ℤ)+2) u l a (by omega) (by omega) with
    ⟨k,p,h,c,d⟩|⟨k,t,p,h,f,m,ne,c,d,x,y,e,o,v,z⟩
  · exact .inl ⟨k.toNat,by omega,by omega,Nat.add_le_add
      (L.marked u.1 a (by omega) (by omega) c d)
      (L.marked u.1 b (i := k) (by omega) (by omega) c (d.trans (deg_sub (seed_in _ _) _ _)))⟩
  exact .inr ⟨k.toNat,t.toNat,by omega,by omega,by omega,by omega,by omega,
    step k p h c x e o,step t f m d y v z⟩

theorem weighted_total {k : ℕ} (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T)
    (len : n = 4*k+1) :
    50*k+16 ≤ (∑ z ∈ L.points, localDeg g T z) +
      (∑ z ∈ L.points, localDeg g (hood g T) z) := by
  let S := hood g T
  let w := fun i => loadAt g T L.v i + loadAt g S L.v i
  have b : L.Contains S := fun i p h c => seed_in _ _ (a i p h c)
  have rim (i : ℕ) (m : i = 0 ∨ i = n) : 8 ≤ w i :=
    Nat.add_le_add (L.rim_lower u.1 a (by omega) i m) (L.rim_lower u.1 b (by omega) i m)
  have total (d : ℕ) (h : d ≤ k) :
      50*d+8 ≤ ∑ i ∈ range (4*d+1), w i := by
    induction d with
    | zero => simpa using rim 0 (.inl rfl)
    | succ d ih =>
      have prev := ih (by omega)
      have gain : 50 ≤ w (4*d+1) + w (4*d+2) + w (4*d+3) + w (4*d+4) :=
        L.weighted_four u l a (4*d) (by omega)
      rw [show 4*(d+1)+1 = 4*d+1+1+1+1+1 by omega,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_succ,Nat.mul_succ]
      omega
  rw [L.sum_points,L.sum_points,← sum_add_distrib]
  change 50*k+16 ≤ ∑ i ∈ range (n+1), w i
  rw [sum_range_succ]
  have pre := total k le_rfl
  rw [← len] at pre
  have last := rim n (.inr rfl)
  omega

end Strip
end Quartic

