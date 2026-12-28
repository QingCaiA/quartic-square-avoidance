import Quartic.Surplus
namespace Quartic

open Finset Growth
variable {V : Type} {g r : V → V → Prop} {n q k : ℕ}

def Hot (g : V → V → Prop) (x : V) :=
  ∃ y, g x y ∧ ¬ LowAt g x ∧ ¬ LowAt g y

def Frequent (L : Strip g n) :=
  ∀ t : ℤ, 0 ≤ t → t+25 ≤ n → ∃ j : ℤ, t < j ∧ j ≤ t+24 ∧ ∃ b, Hot g (L.v j b)

noncomputable def Strip.shift (L : Strip g n) (t : ℤ) (l : 0 ≤ t) (u : t+25 ≤ n) : Strip g 25 where
  v i b := L.v (t+i) b
  inj := by
    intro i j b c hi hi' hj hj' e
    obtain ⟨v,w⟩ := L.inj (by omega) (by omega) (by omega) (by omega) e
    exact ⟨by omega,w⟩
  rung := by
    intro i h r
    exact L.rung _ (by omega) (by omega)
  rail := by
    intro i h r b
    rw [← Int.add_assoc]
    exact L.rail _ (by omega) (by omega) b

noncomputable def Strip.widen (L : Strip r n) (a : Below r g) : Strip g n where
  v := L.v
  inj := L.inj
  rung := fun i l u => a (L.rung i l u)
  rail := fun i l u b => a (L.rail i l u b)

theorem Frequent.mono {L : Strip r n} (p : Frequent L) (a : Below r g) :
    Frequent (L.widen a) := by
  intro t l u
  obtain ⟨j,h,k,b,x,e,m,r⟩ := p t l u
  exact ⟨j,h,k,b,x,a e,fun f => m (LowAt.mono a f),fun f => r (LowAt.mono a f)⟩

variable [DecidableEq V] [Fintype V]

theorem critical_frequent (u : Critical g q) (l : 25 ≤ q) (L : Strip g n) :
    Frequent L := by
  intro t a b
  by_contra no
  apply critical_strip u l (L.shift t a b) (by decide)
  intro i m h c x e
  by_cases p : LowAt g (L.v (t+i) c)
  · exact .inl p
  exact .inr (Classical.byContradiction (fun r => no
    ⟨t+i,by omega,by omega,c,x,e,p,r⟩))

theorem palette_large (h : 1 ≤ n) : 25 ≤ palette n := by
  have aux (j : ℕ) : 4 ≤ cap 3 (j+1) := by
    induction j with
    | zero => decide
    | succ j ih => rw [cap_step]; exact le_trans ih (Nat.le_add_right _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have : 4 ≤ cap 3 j.succ := aux j
  unfold palette
  omega

/-- Both obstructions on the very same strip in the original graph. -/
theorem simultaneous (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (no : ¬Free g (palette (4*k))) :
    ∃ L : Strip g (4*k+1), Frequent L ∧
      ∃ S, L.points ⊆ S ∧ 8*k+4 ≤ S.card ∧ 115*S.card ≤ 38*volume g S + 156 := by
  obtain ⟨r,b,u⟩ := extract s d av no
  have l := palette_large (n := 4*k) (by omega)
  obtain ⟨L⟩ := critical_long (n := 4*k) u (general_width u.2.1) (Nat.lt_succ_self _)
  obtain ⟨S,sub,lo,p⟩ := strip_surplus u (by omega) L
  refine ⟨L.widen b,(critical_frequent u l L).mono b,S,sub,lo,?_⟩
  have := volume_mono b S
  omega

theorem by_strips (s : Simple g) (d : AtMost g 4) (av : Avoidable g) (hk : 1 ≤ k)
    (test : ∀ L : Strip g (4*k+1), Frequent L →
      ∀ S, L.points ⊆ S → 38*volume g S + 156 < 115*S.card) :
    Free g (palette (4*k)) := by
  by_contra no
  obtain ⟨L,h,S,b,_,u⟩ := simultaneous s d av hk no
  exact (not_lt_of_ge u) (test L h S b)

/-- Any fixed rational maximum average degree below 115/38 works. -/
theorem rational_palette {a b : ℕ} (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (gap : 38*a < 115*b) (mad : SparseOn g a b) : Free g (palette (4*(20*b))) := by
  have pos : 0 < b := by omega
  apply density_palette (k := 20*b) s d av
  · intro S h
    have den := mad S
    have step := Nat.mul_le_mul_right S.card (show 38*a+1 ≤ 115*b from gap)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at step
    by_contra bad
    have t := Nat.mul_le_mul_left b (le_of_not_gt bad)
    rw [Nat.mul_add,Nat.mul_left_comm b 115,Nat.mul_left_comm b 38,Nat.mul_comm b 156] at t
    omega
  exact le_trans (by decide : 13 ≤ 25) (palette_large (by omega))

end Quartic
