import Quartic.Locked

namespace Quartic
open Finset Triple
namespace Chain

abbrev V (n : ℕ) := Fin (n+1) × Fin 3
variable {n : ℕ} {x y z w u : V n}

def core (x y : V n) :=
  x.2.val ≤ 1 ∧ y.2.val ≤ 1 ∧
  ((x.2 = y.2 ∧ (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val)) ∨
    (x.2 ≠ y.2 ∧ x.1 = y.1))

def leaf (x y : V n) :=
  x.2.val = 2 ∧ y.2.val ≤ 1 ∧ y.1.val = x.1.val + y.2.val

def graph (x y : V n) := core x y ∨ leaf x y ∨ leaf y x

theorem simple : Simple (graph (n := n)) := by
  constructor
  · intro x
    unfold graph core leaf
    omega
  intro x y h
  unfold graph core leaf at *
  omega

noncomputable def part (x : V n) : ℕ :=
  (x.1.val + (if x.2.val = 0 then 0 else 1)) % 2

theorem parity (h : graph x y) : part x ≠ part y := by
  unfold graph core leaf at h
  unfold part
  split <;> split <;> omega

theorem tri : TriangleFree (graph (n := n)) := by
  intro x y z a b c
  have i := parity a
  have j := parity b
  have k := parity c
  have m (v : V n) : part v < 2 := Nat.mod_lt _ (by decide)
  have := m x
  have := m y
  have := m z
  omega

noncomputable def slot (x y : V n) : Fin 4 :=
  if x.2.val = 2 then ⟨y.2.val,by omega⟩
  else if y.2.val = 2 then 3
  else if x.2 ≠ y.2 then 2
  else if x.1.val < y.1.val then 1 else 0

theorem unique (a : graph x y) (b : graph x z) (t : slot x y = slot x z) : y = z := by
  have l := congrArg Fin.val t
  unfold graph core leaf at a b
  unfold slot at l
  split at l
  · simp only at l
    apply Prod.ext <;> omega
  split at l <;> split at l <;> try split at l
  all_goals try split at l
  all_goals try split at l
  all_goals try split at l
  all_goals try simp only [Fin.val_zero,Fin.val_one] at l
  all_goals apply Prod.ext <;> omega

theorem degree : AtMost (graph (n := n)) 4 := by
  intro x S m
  have inj : Function.Injective (fun y : ↥S => slot x y) :=
    fun y z h => Subtype.ext (unique (m _ y.property) (m _ z.property) h)
  simpa using Fintype.card_le_of_injective _ inj

def diagonal (x y : V n) :=
  x.2.val = 0 ∧ y.2.val = 1 ∧ x.1.val+1 = y.1.val

theorem apart (p : x ≠ y) : x.1 ≠ y.1 ∨ x.2 ≠ y.2 :=
  or_iff_not_imp_left.mpr fun h v => p (Prod.ext (Classical.byContradiction h) v)

theorem leaf_diag (t : Common graph x y u) (h : u.2.val = 2) (ne : x ≠ y) :
    diagonal x y ∨ diagonal y x := by
  have p := apart ne
  unfold Common graph core leaf at t
  unfold diagonal
  omega

theorem common_core (i : Common graph x y z) (j : Common graph x y w)
    (e : x ≠ y) (f : z ≠ w) (a : x.2.val ≤ 1) (b : y.2.val ≤ 1)
    (c : z.2.val ≤ 1) (d : w.2.val ≤ 1) : x.2 ≠ y.2 ∧ z.2 ≠ w.2 ∧
      (diagonal x y ∨ diagonal y x ∨ diagonal z w ∨ diagonal w z) := by
  have l := apart e
  have r := apart f
  have k {p q : V n} (x : graph p q) (u : p.2.val ≤ 1) (v : q.2.val ≤ 1) :
      core p q := x.resolve_right (by unfold leaf; omega)
  have h1 := k i.1 a c
  have h2 := k i.2 b c
  have h3 := k j.1 a d
  have h4 := k j.2 b d
  unfold core at h1 h2 h3 h4
  unfold diagonal
  constructor
  · omega
  constructor
  · omega
  omega

theorem rich_diag (h : Rich graph x y) : diagonal x y ∨ diagonal y x := by
  obtain ⟨ne,a,b,c,i,j,k,p,q,r⟩ := h
  by_cases u : a.2.val = 2
  · exact leaf_diag i u ne
  by_cases v : b.2.val = 2
  · exact leaf_diag j v ne
  by_cases w : c.2.val = 2
  · exact leaf_diag k w ne
  have small {z : V n} (i : graph z a) (j : graph z b) (k : graph z c) : z.2.val ≤ 1 := by
    by_contra bad
    have ab := leaf_diag (show Common graph a b z from
      ⟨simple.2 _ _ i,simple.2 _ _ j⟩) (by omega) p
    have ac := leaf_diag (show Common graph a c z from
      ⟨simple.2 _ _ i,simple.2 _ _ k⟩) (by omega) q
    unfold diagonal at ab ac
    have := apart r
    omega
  have m := small i.1 j.1 k.1
  have l := small i.2 j.2 k.2
  have h1 := (common_core i j ne p m l (by omega) (by omega)).2.1
  have h2 := (common_core i k ne q m l (by omega) (by omega)).2.1
  have h3 := (common_core j k ne r m l (by omega) (by omega)).2.1
  omega

end Chain
end Quartic

