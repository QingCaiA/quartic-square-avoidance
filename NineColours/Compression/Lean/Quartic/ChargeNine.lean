import Quartic.Bridge9
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Quartic.Core
open Finset
noncomputable def pairs (n : ℕ) := n * (n-1) / 2
noncomputable def volume (l i : ℕ) := l*i + l*(l-1)
noncomputable def high (l i r : ℕ) := if 5 ≤ l + 2*i then r else 0

/-- b counts arrows from leaves to leaves, t from interiors to leaves,
r leaves with two incoming arrows, z pairs of leaves with a shared target. -/
structure Angles (l i b t r z : ℕ) : Prop where
  slots : l+i ≤ 4
  votes : l+2*i ≤ 6
  leaves : l+2*i+pairs l ≤ 6+b
  interior : 2*i ≤ pairs (4-l)+t
  twice : b+t ≤ l+r
  sent : t ≤ 2*i
  subset : r ≤ l
  fork : r ≤ z+t
  low : i ≤ 1 → r ≤ b

theorem cost (l i b t r z : ℕ) (h : Angles l i b t r z) :
    volume l i + r ≤ 2*l + b + z + 2*high l i r := by
  rcases h with ⟨s,v,k,m,u,h1,h2,w,d⟩
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl <;>
    simp [volume, high, pairs] at k m ⊢ <;> split_ifs <;> omega

/-- A single mixed meeting would have degree one, all the other
vertices degree two in the auxiliary graph of meetings. -/
theorem parity (n e : ℕ) (degree : 2*e = 2*n+1) : False := by omega

/-- Each pair is charged at least twice: w locations with at least
one leaf, d of those with two leaves. A bare leaf pair pays twice. -/
theorem repeated (w d b z : ℕ) (seen : 1 ≤ w) (disjoint : b+z ≤ d)
    (noMixed : w = 1 → 1 ≤ d) (again : 0 < b+z → 2 ≤ w) :
    2+b+z ≤ w+d := by omega

variable {V : Type} [Fintype V]

/-- A ledger is supplied for each subfamily of chosen paths.
D counts ordered pairs of distinct meeting paths. -/
structure Ledger (V : Type) [Fintype V] (k D : ℕ) where
  l : V → ℕ
  i : V → ℕ
  b : V → ℕ
  t : V → ℕ
  r : V → ℕ
  z : V → ℕ
  localBound : ∀ v, Angles (l v) (i v) (b v) (t v) (r v) (z v)
  edges : Finset (V × V)
  twoEnds : ∑ v, r v = 2 * edges.card
  highEnds : (∑ v, high (l v) (i v) (r v)) ≤ edges.card
  endpoints : ∑ v, l v ≤ 4*k
  duplicates : D + (∑ v, b v) + (∑ v, z v) ≤ ∑ v, volume (l v) (i v)

theorem scale (n : ℕ) (f : V → ℕ) : (∑ v, n * f v) = n * ∑ v, f v := by
  classical
  suffices ∀ S : Finset V, (∑ v ∈ S, n * f v) = n * ∑ v ∈ S, f v from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T m ih => rw [sum_insert m,sum_insert m,ih,Nat.mul_add]

theorem Ledger.average {k D : ℕ} (s : Ledger V k D) : D ≤ 8*k := by
  have h : (∑ v, (volume (s.l v) (s.i v) + s.r v)) ≤
      ∑ v, (2*s.l v + s.b v + s.z v + 2*high (s.l v) (s.i v) (s.r v)) :=
    sum_le_sum fun v _ => cost _ _ _ _ _ _ (s.localBound v)
  simp only [sum_add_distrib,scale] at h
  have := s.twoEnds
  have := s.highEnds
  have := s.endpoints
  have := s.duplicates
  omega

end Quartic.Core
