import Quartic.Track
namespace Quartic
open Finset Growth
variable {V C : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {F : Edge V → C} {e f : Edge V} {n : ℕ}

def Line (g : V → V → Prop) (F : Edge V → C) (e f : Edge V) (n : ℕ) :=
  ∃ L : Strip g n, ({L.v n false,L.v n true} : Edge V) = f ∧
    ∀ i : ℤ, 0 ≤ i → i ≤ n → ({L.v i false,L.v i true} : Edge V) ∈ ball (Hop g F) e n

theorem first_line (s : Simple g) (h : Live g e) : Line g F e e 0 := by
  obtain ⟨x,y,p,rfl⟩ := h
  let v (_ : ℤ) (b : Bool) := if b then y else x
  have inj : Function.Injective (v 0) := by
    have := sep s p
    intro a b
    cases a <;> cases b <;> simp [v,this,this.symm]
  refine ⟨⟨v,?_,fun _ _ _ => p,?_⟩,rfl,?_⟩
  · exact fun {_ _ _ _} i j k l eq => ⟨by omega,inj eq⟩
  · intro i l u
    omega
  intro i _ _
  rw [ball_zero,mem_singleton]
  rfl

theorem lengthen (s : Simple g) (k : DistinctAt g F) (h : Live g e)
    {b : Edge V} (pre : Line g F e b n) (step : Hop g F b f)
    (new : f ∈ shell (Hop g F) e n) : Line g F e f (n+1) := by
  obtain ⟨L,rfl,old⟩ := pre
  obtain ⟨z,t,p,rfl⟩ := step.orient s
  let r (b : Bool) := if b then z else t
  let v (i : ℤ) (b : Bool) := if i ≤ n then L.v i b else r b
  have rinj : Function.Injective r := by
    have := sep s p.c
    intro a b
    cases a <;> cases b <;> simp [r,this,this.symm]
  have away (i : ℤ) (a b : Bool) (l : 0 ≤ i) (u : i ≤ n) : L.v i a ≠ r b := by
    intro eq
    have m := old i l u
    obtain ⟨le,ce⟩ := ball_live h m
    have cf := (ball_live h (mem_sdiff.mp new).1).2
    have i1 : L.v i a ∈ ({L.v i false,L.v i true} : Edge V) := by cases a <;> simp
    have i2 : r b ∈ ({z,t} : Edge V) := by cases b <;> simp [r]
    exact k _ _ le step.flip.live (fun e => (mem_sdiff.mp new).2 (e ▸ m))
      (not_disjoint_iff.mpr ⟨_,i1,eq.symm ▸ i2⟩) (ce.symm.trans cf)
  refine ⟨⟨v,?_,?_,?_⟩,?_,?_⟩
  · intro i j a b il ih jl jh eq
    unfold v at eq
    split at eq <;> split at eq
    · exact L.inj il (by omega) jl (by omega) eq
    · exact (away _ _ _ il (by omega) eq).elim
    · exact (away _ _ _ jl (by omega) eq.symm).elim
    exact ⟨by omega,rinj eq⟩
  · intro i l u
    by_cases hi : i ≤ ↑n
    · simpa only [v,if_pos hi] using L.rung i l hi
    simpa only [v,if_neg hi,r,Bool.false_eq_true,if_false,if_true] using s.2 _ _ p.c
  · intro i l u b
    by_cases hi : i < ↑n
    · have q : i+1 ≤ ↑n := by omega
      simpa only [v,if_pos q,if_pos hi.le] using L.rail i l hi b
    have eq : i = n := by omega
    subst i
    simp only [v,if_pos le_rfl,if_neg (show ¬ (n : ℤ)+1 ≤ n by omega)]
    cases b
    · exact s.2 _ _ p.d
    exact p.b
  · simp [v,r,pair_comm t z]
  intro i l u
  by_cases hi : i ≤ ↑n
  · simpa only [v,if_pos hi] using Growth.inside (old i l hi)
  simpa only [v,if_neg hi,r,Bool.false_eq_true,if_false,if_true,pair_comm t z]
    using (mem_sdiff.mp new).1

theorem shell_line (s : Simple g) (k : DistinctAt g F) (h : Live g e)
    (u : f ∈ shell (Hop g F) e n) : Line g F e f (n+1) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b,i,j⟩ := parent u
    rw [ball_zero,mem_singleton] at i
    subst b
    exact lengthen s k h (first_line s h) j u
  | succ n ih =>
    obtain ⟨b,i,j⟩ := prev u
    exact lengthen s k h (ih i) j u

end Quartic
