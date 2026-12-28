import Quartic.Slab

namespace Quartic
open Finset Exchange
namespace Comb
namespace Interval

variable {n m N k : ℕ} (D : Interval n m) (i : Fin (n+1)) {a b : ℤ}

noncomputable def bit (b : Bool) : Fin 2 := if b then 1 else 0

noncomputable def pos (a : ℤ) : B n :=
  (D.f (max 0 ((m : ℤ)-a)), if m < a then 1 else 0)

theorem position (la : 0 ≤ a) (ha : a ≤ (m : ℤ)+1)
    (lb : 0 ≤ b) (hb : b ≤ (m : ℤ)+1) (e : D.pos a = D.pos b) : a = b := by
  unfold pos at e
  obtain ⟨h,t⟩ := Prod.mk.inj e
  have p := D.dist (a := max 0 ((m : ℤ)-a)) (b := max 0 ((m : ℤ)-b))
    (by omega) (by omega) (by omega) (by omega)
  split at t <;> split at t <;> omega

theorem move (l : 0 ≤ a) (h : a ≤ m) : tree (D.pos a) (D.pos (a+1)) := by
  by_cases endp : a = m
  · have w : max 0 ((m : ℤ)-a) = max 0 ((m : ℤ)-(a+1)) := by omega
    unfold pos
    rw [if_neg (show ¬ (m : ℤ) < a by omega),if_pos (show (m : ℤ) < a+1 by omega),w]
    exact ⟨.inl ⟨rfl,by change (0 : Fin 2) ≠ 1; decide⟩,fun x =>
      (by decide : (0 : Fin 2) ≠ 1) x.1⟩
  have p := D.dist (a := max 0 ((m : ℤ)-a)) (b := max 0 ((m : ℤ)-(a+1)))
    (by omega) (by omega) (by omega) (by omega)
  unfold pos
  rw [if_neg (show ¬ (m : ℤ) < a by omega),if_neg (show ¬ (m : ℤ) < a+1 by omega)]
  exact ⟨.inr ⟨rfl,by simp only [Fin.val_zero]; omega⟩,fun x =>
    (by decide : (0 : Fin 2) ≠ 1) x.1⟩

noncomputable def ladder (lo : m ≤ N) (hi : N ≤ m+1) : Strip (graph (n := n)) N where
  v a b := put i (D.pos a,bit b)
  inj := by
    intro a b u v p q r s e
    obtain ⟨f,g⟩ := Prod.mk.inj (inject i e)
    exact ⟨D.position p (by omega) r (by omega) f,
      by cases u <;> cases v <;> first | rfl | exact absurd g (by decide)⟩
  rung := fun _ _ _ => edge _ (vertical_edge _)
  rail := fun _ l h _ => edge _ (tree_adj (D.move l (by omega)) _)

theorem in_slab (lo : m ≤ N) (hi : N ≤ m+1) :
    (D.ladder i lo hi).points ⊆ D.slab i := by
  have each (b) : (D.ladder i lo hi).row b ⊆ D.slab i := by
    intro x h
    obtain ⟨j,u,rfl⟩ := mem_image.mp h
    exact D.inside i (a := max 0 ((m : ℤ)-j)) (by omega) (by omega) _ _
  exact union_subset (each _) (each _)

theorem coordinate (lo : m ≤ N) (hi : N ≤ m+1) (_l : 0 ≤ a) (h : a ≤ m)
    (b : Bool) : (D.ladder i lo hi).v a b = D.pt i ((m : ℤ)-a) 0 (bit b) := by
  change put _ (D.pos a,_) = _
  unfold pos
  rw [if_neg (show ¬ (m : ℤ) < a by omega),max_eq_right (by omega)]
  rfl

theorem near (lo : m ≤ N) (hi : N ≤ m+1) :
    D.slab i ⊆ hood graph (D.ladder i lo hi).points := by
  intro x h
  obtain ⟨j,p,r⟩ := mem_biUnion.mp h
  have u := mem_range.mp p
  obtain ⟨l,v,rfl⟩ := (D.member i _ _).mp r
  have q : D.pt i j 0 v ∈ (D.ladder i lo hi).points := by
    obtain ⟨b,hb⟩ : ∃ b : Bool, bit b = v := by
      rcases show v = 0 ∨ v = 1 by omega with rfl|rfl
      · exact ⟨false,rfl⟩
      exact ⟨true,rfl⟩
    have a := (D.ladder i lo hi).contains_points ((m : ℤ)-j) (by omega) (by omega) b
    rw [D.coordinate i lo hi (by omega) (by omega),sub_sub_cancel,hb] at a
    exact a
  rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
  · exact seed_in _ _ q
  exact next_in q (D.spoke i j v)

theorem frequent (lo : m ≤ N) (hi : N ≤ m+1) : Frequent (D.ladder i lo hi) := by
  intro t tl th
  refine ⟨t+1,by omega,by omega,false,?_⟩
  rw [D.coordinate i lo hi (by omega) (by omega)]
  exact D.hot i (by omega) (by omega)

theorem witness (lo : m ≤ 4*k+1) (hi : 4*k+1 ≤ m+1) :
    LocalWitness k (D.ladder i lo hi) := by
  have v := D.mass i
  have t := D.count i
  exact ⟨D.frequent i lo hi,D.slab i,D.in_slab i lo hi,D.near i lo hi,
    by omega,by omega,by omega,by omega⟩

end Interval

variable {n k : ℕ}

theorem ends (len : 2*(4*k+1) ≤ n) (i : Fin (n+1)) (e : Edge (V n)) (h : e ∈ bars i) :
    ∃ L : Strip graph (4*k+1), LocalWitness k L ∧ rungAt L (4*k+1 : ℕ) = e ∧
      ∀ a : ℤ, 0 ≤ a → a ≤ ↑(4*k+1 : ℕ) → rungAt L a ∈ bars i := by
  obtain ⟨⟨j,u⟩,_,rfl⟩ := mem_image.mp h
  let m := 4*k+1 - u.val
  have lo : m ≤ 4*k+1 := by unfold m; omega
  have hi : 4*k+1 ≤ m+1 := by unfold m; omega
  obtain ⟨D,r⟩ := interval_at (m := m) j (by omega)
  refine ⟨D.ladder i lo hi,D.witness i lo hi,?_,fun a _ _ => mem_image.mpr
    ⟨D.pos a,mem_univ _,rfl⟩⟩
  change bar i (D.pos (4*k+1 : ℕ)) = bar i (j,u)
  apply congrArg
  unfold Interval.pos
  rw [show max 0 ((m : ℤ)-↑(4*k+1 : ℕ)) = 0 by omega,r]
  apply congrArg (fun b : Fin 2 => (j,b))
  unfold m
  split <;> omega

end Comb
end Quartic

