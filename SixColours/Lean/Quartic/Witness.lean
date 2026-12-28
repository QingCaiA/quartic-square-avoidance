import Quartic.LocalMass
namespace Quartic
open Finset Growth
variable {V : Type} {g r : V → V → Prop} {n q k : ℕ}

theorem palette_room (hk : 1 ≤ k) : 6*(8*k+4) < palette (4*k) := by
  have aux (i : ℕ) : 6*(8*(i+1)+4) < palette (4*(i+1)) := by
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      have x := palette_formula (4*(i+1))
      have y := palette_formula (4*(i.succ+1))
      rw [show 4*(i.succ+1) = 4*(i+1)+4 by omega,pow_add] at y
      rw [show 4*(i.succ+1) = 4*(i+1)+4 by omega]
      rw [show (2 : ℕ)^4 = 16 by decide] at y
      omega
  have a := aux (k-1)
  rwa [show k-1+1 = k by omega] at a

variable [DecidableEq V] [Fintype V]

/-- A witness in the original host. The set is between the strip and
its closed one-neighbourhood, including both endpoints of each rung. -/
def LocalWitness (k : ℕ) (L : Strip g (4*k+1)) :=
  Frequent L ∧ ∃ S, L.points ⊆ S ∧ S ⊆ hood g L.points ∧
    8*k+4 ≤ S.card ∧
    3*S.card + k ≤ volume g S + 28 ∧
    4*S.card ≤ volume g S + (8*k+4) + 36 ∧
    28*S.card ≤ 9*volume g S + 264

/-- Only ends of the qualifying strips need to be kept. -/
def Tip (g : V → V → Prop) (k : ℕ) (x : V) :=
  ∃ L : Strip g (4*k+1), LocalWitness k L ∧ x ∈ ({L.v (4*k+1 : ℕ) false,
    L.v (4*k+1 : ℕ) true} : Edge V)

theorem witness_up (sub : Below r g) (u : Critical r q)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q) (L : Strip r (4*k+1)) :
    LocalWitness k (L.widen sub) := by
  let S := hood r L.points
  have ht := seed_in r L.points
  have len : 8*k+4 ≤ S.card := by
    have := card_le_card ht
    have m := L.count_points
    unfold S
    omega
  have hi : S ⊆ hood g L.points := by
    intro x m
    rcases mem_union.mp m with t|t
    · exact seed_in _ _ t
    obtain ⟨y,a,e⟩ := mem_biUnion.mp t
    exact next_in a (sub (adj.mp e))
  have live := palette_room hk
  have p := (critical_frequent u (by omega) L).mono sub
  obtain ⟨a,b,c⟩ := L.local_mass (k := k) u rfl (by omega)
  have m := volume_mono sub S
  change 3*S.card + k ≤ volume r S + 28 at a
  change 4*S.card ≤ volume r S + (8*k+4) + 36 at b
  change 28*S.card ≤ 9 * volume r S + 264 at c
  exact ⟨p,S,ht,hi,len,by omega,by omega,by omega⟩

theorem local_obstruction (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (no : ¬Free g (palette (4*k))) :
    ∃ L : Strip g (4*k+1), LocalWitness k L := by
  obtain ⟨r,sub,u⟩ := extract s d av no
  obtain ⟨L⟩ := critical_long (n := 4*k) u (general_width u.2.1) (Nat.lt_succ_self _)
  exact ⟨_,witness_up sub u hk le_rfl L⟩

theorem local_test (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (test : ∀ L : Strip g (4*k+1), ¬LocalWitness k L) :
    Free g (palette (4*k)) := by
  by_contra no
  obtain ⟨L,h⟩ := local_obstruction s d av hk no
  exact test L h

theorem mad_bound {a b : ℕ} (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (cut : 264*b < (28*b-9*a)*(8*k+4)) (mad : SparseOn g a b) :
    Free g (palette (4*k)) := by
  apply local_test s d av hk
  rintro L ⟨_,S,_,_,size,_,_,bound⟩
  have p := Nat.mul_le_mul_left b bound
  rw [Nat.mul_add,Nat.mul_left_comm b 28,Nat.mul_left_comm b 9,Nat.mul_comm b 264] at p
  have t := mad S
  have z := lt_of_lt_of_le cut (Nat.mul_le_mul_left _ size)
  rw [Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc] at z
  omega

theorem mad_palette {a b : ℕ} (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (gap : 9*a < 28*b) (mad : SparseOn g a b) : Free g (palette (4*(33*b))) := by
  apply mad_bound s d av (by omega) _ mad
  have h := Nat.mul_le_mul_right (8*(33*b)+4) (show 1 ≤ 28*b-9*a by omega)
  omega

theorem three_one (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (mad : SparseOn g 31 10) : Free g (palette (4*(33*10))) :=
  mad_palette (a := 31) (b := 10) s d av (by decide) mad

theorem three_zero_two (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (mad : SparseOn g 151 50) : Free g (palette 140) := by
  apply local_test (k := 35) s d av (by decide)
  rintro L ⟨_,S,_,_,_,a,b,_⟩
  have := mad S
  omega

end Quartic

