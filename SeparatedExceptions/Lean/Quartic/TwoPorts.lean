import Quartic.Expansion

namespace Quartic
open Finset
namespace Strip
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {n q : ℕ} (L : Strip g n)
  {i : ℤ} {T S : Finset V}

/-- T is the seed. Every neighbour of the relevant ladder vertices belongs to S.
If only one column can leave T, a square on a middle rail stays in T. -/
theorem rail_inside (s : Simple g) (a : L.Contains T)
    (il : 2 ≤ i) (ir : i+2 < n)
    (h : ∀ j : ℤ, i-1 ≤ j → j ≤ i+2 → ∀ c, localDeg g T (L.v j c) ≤ 3)
    (single : ∀ j k : ℤ, i-1 ≤ j → j ≤ i+2 → i-1 ≤ k → k ≤ i+2 →
      ∀ c d x y, g (L.v j c) x → x ∉ T → g (L.v k d) y → y ∉ T → j = k)
    {b : Bool} {z t : V} (p : Quad g (L.v i b) (L.v (i+1) b) z t) : t ∈ T ∧ z ∈ T := by
  have left := L.degThree s a (i := i) ⟨by omega,by omega⟩ b
  have right := L.degThree s a (i := i+1) ⟨by omega,by omega⟩ b
  have it : t ∈ T := by
    by_contra ot
    have iz : z ∈ T := by
      by_contra oz
      have := single i (i+1) (by omega) (by omega) (by omega) (by omega) _ _ _ _
        (s.2 _ _ p.d) ot p.b oz
      omega
    obtain ⟨k,d,hk,rfl⟩ := right.2 (h _ (by omega) (by omega) _) _ iz p.b
    unfold Near at hk
    have eq := single i k (by omega) (by omega) (by omega) (by omega) _ _ _ _
      (s.2 _ _ p.d) ot p.c ot
    have bd : d = b := by
      rcases hk with j|j
      · omega
      exact j.2
    exact p.e (by rw [eq,bd])
  refine ⟨it,?_⟩
  by_contra oz
  obtain ⟨j,c,hj,rfl⟩ := left.2 (h _ (by omega) (by omega) _) _ it (s.2 _ _ p.d)
  unfold Near at hj
  have eq := single (i+1) j (by omega) (by omega) (by omega) (by omega) _ _ _ _
    p.b oz (s.2 _ _ p.c) oz
  have bc : c = b := by
    rcases hj with f|f
    · omega
    exact f.2
  exact p.f (by rw [eq,bc])

theorem protected_rail (s : Simple g) (a : L.Contains T)
    (il : 2 ≤ i) (ir : i+2 < n)
    (h : ∀ j : ℤ, i-1 ≤ j → j ≤ i+2 → ∀ c, localDeg g T (L.v j c) ≤ 3)
    (single : ∀ j k : ℤ, i-1 ≤ j → j ≤ i+2 → i-1 ≤ k → k ≤ i+2 →
      ∀ c d x y, g (L.v j c) x → x ∉ T → g (L.v k d) y → y ∉ T → j = k)
    (b : Bool) : Only g (L.v i b) (L.v (i+1) b) (L.v (i+1) (!b)) (L.v i (!b)) := by
  intro z t p
  obtain ⟨it,iz⟩ := L.rail_inside s a il ir h single p
  have left := L.degThree s a (i := i) ⟨by omega,by omega⟩ b
  have right := L.degThree s a (i := i+1) ⟨by omega,by omega⟩ b
  obtain ⟨j,c,hj,rfl⟩ := left.2 (h _ (by omega) (by omega) _) _ it (s.2 _ _ p.d)
  obtain ⟨k,d,hk,rfl⟩ := right.2 (h _ (by omega) (by omega) _) _ iz p.b
  unfold Near at hj hk
  obtain ⟨w,f,v,e⟩ := (L.degThree s a (i := k) ⟨by omega,by omega⟩ d).2
    (h _ (by omega) (by omega) _) _ it p.c
  unfold Near at v
  obtain ⟨rfl,rfl⟩ := L.inj (by omega) (by omega) (by omega) (by omega) e
  have nj : ¬(j = i+1 ∧ c = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.f rfl
  have nk : ¬(k = i ∧ d = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.e rfl
  have out : j = i ∧ k = i+1 ∧ c = (!b) ∧ d = (!b) := by
    cases c <;> cases b <;> cases d <;> simp at hj hk v nj nk ⊢ <;> omega
  obtain ⟨rfl,rfl,hc,hd⟩ := out
  rw [hc,hd]
  exact ⟨rfl,rfl⟩

variable [Fintype V]

/-- In every four consecutive internal columns, either an extra
edge within T occurs or two different columns have an exit. -/
theorem two_ports (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T)
    (il : 2 ≤ i) (ir : i+2 < n) :
    (∃ j : ℤ, i-1 ≤ j ∧ j ≤ i+2 ∧ ∃ c, 4 ≤ localDeg g T (L.v j c)) ∨
    (∃ j k : ℤ, i-1 ≤ j ∧ j ≤ i+2 ∧ i-1 ≤ k ∧ k ≤ i+2 ∧ j ≠ k ∧
      ∃ c d x y, g (L.v j c) x ∧ x ∉ T ∧ g (L.v k d) y ∧ y ∉ T) := by
  by_contra none
  have h (j : ℤ) (p : i-1 ≤ j) (r : j ≤ i+2) (c) : localDeg g T (L.v j c) ≤ 3 :=
    Nat.le_of_not_lt (fun z => none (.inl ⟨j,p,r,c,z⟩))
  have single : ∀ j k : ℤ, i-1 ≤ j → j ≤ i+2 → i-1 ≤ k → k ≤ i+2 →
      ∀ c d x y, g (L.v j c) x → x ∉ T → g (L.v k d) y → y ∉ T → j = k := by
    intro j k b c d e f w x y r t v m
    exact Classical.byContradiction (fun ne => none (.inr ⟨j,k,b,c,d,e,ne,f,w,x,y,r,t,v,m⟩))
  have s := u.1
  have x := L.protected_rail s a il ir h single false
  have y := L.protected_rail s a il ir h single true
  have p : Quad g (L.v i false) (L.v (i+1) false) (L.v (i+1) true) (L.v i true) :=
    ⟨L.rail _ (by omega) (by omega) _,L.rung _ (by omega) (by omega),
      s.2 _ _ (L.rail _ (by omega) (by omega) _),s.2 _ _ (L.rung _ (by omega) (by omega)),
      fun e => by have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega,
      fun e => by have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega⟩
  exact no_private u l p x (fun {_ _} e => (y (e.rev s)).symm)

end Strip
end Quartic

