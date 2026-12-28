import Quartic.Mass
namespace Quartic
open Finset Growth
variable {V : Type} [DecidableEq V] [Fintype V] {g r : V → V → Prop}
  {S T : Finset V} {q k n : ℕ}

omit [Fintype V] in
theorem extension_mass (s : Simple g) (m : Peak g T S) :
    (∑ z ∈ T, localDeg g S z) + (S.card - T.card)*2 ≤ volume g S := by
  have l : ∑ _z ∈ S \ T, (2 : ℕ) ≤ ∑ z ∈ S \ T, localDeg g S z :=
    sum_le_sum fun z i => m.lower s (mem_sdiff.mp i).1 (mem_sdiff.mp i).2
  have mul (a : ℕ) : a • (2 : ℕ) = a*2 := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,ih,Nat.succ_mul]
  rw [sum_const,mul,card_sdiff m.1] at l
  have w := sum_sdiff m.1 (f := localDeg g S)
  unfold volume
  omega

/-- A large induced subgraph whose degree sum is at least
(115 |S| - 156)/38. The same set contains the given strip. -/
theorem strip_surplus (u : Critical g q) (l : 13 ≤ q) (L : Strip g (4*k+1)) :
    ∃ S, L.points ⊆ S ∧ 8*k+4 ≤ S.card ∧ 115*S.card ≤ 38*volume g S + 156 := by
  obtain ⟨S,m⟩ := peak_exists g L.points
  have a := L.contains_points
  have b : L.Contains S := fun i h j c => m.1 (a i h j c)
  have gain := L.blocks u.1 b 25 k rfl (L.block_gain u l a m)
  have base : 24*k+8 ≤ volume g L.points := by
    apply L.blocks u.1 a 24 k rfl
    intro j hj
    have f := L.middle u.1 a (j+1) (by omega) (by omega)
    have v := L.middle u.1 a (j+2) (by omega) (by omega)
    have w := L.middle u.1 a (j+3) (by omega) (by omega)
    have p := L.middle u.1 a (j+4) (by omega) (by omega)
    omega
  have size := L.count_points
  have sub := card_le_card m.1
  have mass := extension_mass u.1 m
  have up := m.2 _ (Subset.refl _)
  exact ⟨S,m.1,by omega,by omega⟩

omit [DecidableEq V] [Fintype V] in
theorem volume_mono (b : Below r g) (S : Finset V) : volume r S ≤ volume g S := by
  classical
  apply sum_le_sum
  intro x _
  unfold localDeg
  apply card_le_card
  intro y m
  exact mem_filter.mpr ((mem_filter.mp m).imp_right (fun e => b e))

noncomputable def palette (n : ℕ) := cap 3 n * 6 + 1

theorem palette_formula (n : ℕ) : palette n + 11 = 18 * 2^n := by
  have w : cap 3 n + 2 = 3 * 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [cap_step,pow_succ]
      change cap 3 n + 3 * 2^n + 2 = _
      omega
  unfold palette
  omega

/-- A sufficient density condition, imposed only on subsets above a size cutoff. -/
theorem density_palette (s : Simple g) (deg : AtMost g 4) (av : Avoidable g)
    (guard : ∀ S : Finset V, 8*k+4 ≤ S.card → 38*volume g S + 156 < 115*S.card)
    (l : 13 ≤ palette (4*k)) : Free g (palette (4*k)) := by
  by_contra no
  obtain ⟨r,b,u⟩ := extract s deg av no
  obtain ⟨L⟩ := critical_long (n := 4*k) u (general_width u.2.1) (Nat.lt_succ_self _)
  obtain ⟨S,_,lo,w⟩ := strip_surplus u l L
  have := guard S lo
  have := volume_mono b S
  omega

theorem sparse_palette (s : Simple g) (deg : AtMost g 4) (av : Avoidable g)
    (d : SparseOn g 151 50) : Free g (palette 324) := by
  apply density_palette (k := 81) s deg av
  · intro S h
    have := d S
    omega
  decide +kernel

end Quartic
