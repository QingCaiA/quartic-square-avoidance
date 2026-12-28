import Quartic.Weighted
namespace Quartic
open Finset
namespace Strip

variable {V : Type} [DecidableEq V] {g : V → V → Prop} {n k q : ℕ} (L : Strip g n)

noncomputable def ends := ({L.v 0 false,L.v 0 true,L.v n false,L.v n true} : Finset V)

theorem end_small : L.ends.card ≤ 4 := by
  have x := card_insert_le (L.v 0 false) {L.v 0 true,L.v n false,L.v n true}
  have y := card_insert_le (L.v 0 true) {L.v n false,L.v n true}
  have z : ({L.v n false,L.v n true} : Finset V).card ≤ 2 := card_le_two
  unfold ends
  omega

theorem end_subset : L.ends ⊆ L.points := by
  intro x h
  simp only [ends,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact L.contains_points _ (by omega) (by omega) _

theorem end_low (s : Simple g) (x : V) (m : x ∈ L.points)
    (lo : localDeg g L.points x ≤ 2) : x ∈ L.ends := by
  have loc : ∃ j : ℕ, j < n+1 ∧ ∃ b, L.v j b = x := by
    rcases mem_union.mp m with h|h
    · obtain ⟨j,a,e⟩ := mem_image.mp h
      exact ⟨j,mem_range.mp a,false,e⟩
    obtain ⟨j,a,e⟩ := mem_image.mp h
    exact ⟨j,mem_range.mp a,true,e⟩
  obtain ⟨j,a,b,rfl⟩ := loc
  by_cases h : j = 0 ∨ j = n
  · rcases h with rfl|rfl <;> cases b <;> simp [ends]
  have i := (L.degThree s L.contains_points (i := j) ⟨by omega,by omega⟩ b).1
  omega

theorem plain_total (s : Simple g) (len : n = 4*k+1) :
    24*k+8 ≤ volume g L.points := by
  apply L.blocks s L.contains_points 24 k len
  intro j hj
  have f := L.middle s L.contains_points (j+1) (by omega) (by omega)
  have v := L.middle s L.contains_points (j+2) (by omega) (by omega)
  have w := L.middle s L.contains_points (j+3) (by omega) (by omega)
  have p := L.middle s L.contains_points (j+4) (by omega) (by omega)
  omega

variable [Fintype V]

/-- No distant vertices are used. Both lower bounds are useful when
the number of neighbours outside the strip is known. -/
theorem local_mass (u : Critical g q) (len : n = 4*k+1)
    (hq : 6*(8*k+4) < q) :
    let S := hood g L.points
    (3*S.card + k ≤ volume g S + 28) ∧
    (4*S.card ≤ volume g S + (8*k+4) + 36) ∧
    (28*S.card ≤ 9*volume g S + 264) := by
  have count : L.points.card = 8*k+4 := by rw [L.count_points]; omega
  have lo := L.plain_total u.1 len
  have more := expansion u (T := L.points) (by omega) L.end_subset (L.end_low u.1)
  have e := L.end_small
  have w := L.weighted_total u (by omega) L.contains_points len
  change 50*k+16 ≤ volume g L.points + _ at w
  have cross := double_cross u.1 (seed_in g L.points)
  dsimp only
  exact ⟨by omega,by omega,by omega⟩

end Strip
end Quartic

