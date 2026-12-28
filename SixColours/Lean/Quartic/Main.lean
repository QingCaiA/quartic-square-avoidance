import Quartic.Clusters

namespace Quartic

/-- The unrestricted degree-four question. This definition is not an assertion. -/
def UniformFour : Prop :=
  ∃ q : ℕ, ∀ (V : Type) [Fintype V] (g : V → V → Prop),
    Simple g → AtMost g 4 → Avoidable g → Free g q

/-- Any negative answer must simultaneously produce these two obstructions.
The graph is still avoidable. The colour limit grows with k. -/
theorem necessary_for_negative (u : ¬UniformFour) {k : ℕ} (h : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (g : V → V → Prop),
    Simple g ∧ AtMost g 4 ∧ Avoidable g ∧ ¬ Free g (palette (4*k)) ∧
    ∃ L : Strip g (4*k+1), Frequent L ∧
      ∃ S, L.points ⊆ S ∧ 8*k+4 ≤ S.card ∧ 115*S.card ≤ 38*volume g S + 156 := by
  classical
  by_contra no
  apply u
  refine ⟨palette (4*k),?_⟩
  intro V v g s d a
  by_contra fail
  exact no ⟨V,v,inferInstance,g,s,d,a,fail,simultaneous s d a h fail⟩

/-- Positive results on finite simple graphs. Unused palette entries are allowed. -/
theorem finite_bounds {V : Type} [Fintype V] {g : V → V → Prop}
    (s : Simple g) (d : AtMost g 4) (a : Avoidable g) :
    (SeparatedFour g → Free g 295) ∧
    (∀ m : ℕ, Clusters g m → Free g (palette (24*(m+1)))) ∧
    (SparseOn g 151 50 → Free g (palette 324)) ∧
    (∀ i j : ℕ, 38*i < 115*j → SparseOn g i j → Free g (palette (4*(20*j)))) := by
  classical
  exact ⟨separated_palette_four s d a,fun _ => clustered_palette s d a,
    sparse_palette s d a,fun _ _ => rational_palette s d a⟩

end Quartic
