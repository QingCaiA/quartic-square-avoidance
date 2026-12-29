import Quartic.Scale
namespace Quartic
open Finset

/-- Positive upper bounds, also on the edgeless graphs. -/
def PositiveFour := ∃ q : ℕ, 0 < q ∧ ∀ (V : Type) [Fintype V] (g : V → V → Prop),
  Simple g → AtMost g 4 → Avoidable g → Free g q

theorem positive_iff : PositiveFour ↔ UniformFour := by
  constructor
  · rintro ⟨q,_,p⟩
    exact ⟨q,p⟩
  rintro ⟨q,h⟩
  exact ⟨q+1,Nat.succ_pos _,fun V _ g s d a => enlarge (Nat.le_succ q) (h V g s d a)⟩

theorem finite_palette {V : Type} [Fintype V] {g : V → V → Prop} (s : Simple g)
    (d : AtMost g 4) : Avoidable g ↔ ∃ q : ℕ, 0 < q ∧ Free g q := by
  classical
  refine ⟨fun a => ?_,fun ⟨_,_,h⟩ => h.possible⟩
  let n := Fintype.card V
  refine ⟨palette n,Nat.succ_pos _,without_strip s d a (general_width d)
    (n := n) ?_ (Nat.lt_succ_self _)⟩
  intro L
  have m := card_le_univ L.points
  rw [L.count_points] at m
  change 2*(n+1+1) ≤ n at m
  omega

/-- Uniform statements on the finite side of the original problem. -/
theorem results {V : Type} [Fintype V] [DecidableEq V] {g : V → V → Prop}
    (s : Simple g) (d : AtMost g 4) (av : Avoidable g) :
    (∀ a b : ℕ, 9*a < 28*b → SparseOn g a b → Free g (palette (4*(33*b)))) ∧
    (∀ k w : ℕ, 1 ≤ k → ∀ W : V → Prop, (∀ x, Tip g k x → W x) →
      OrderedBags g W w → Free g (max (palette (4*k)) (4*w))) ∧
    (∀ k q : ℕ, 1 ≤ k → palette (4*k) ≤ q → ¬ Free g q →
      ∃ A, Family g k q A ∧
        (∀ T : Finset V, (∀ M ∈ A, support M ⊆ T) → (q+1)*q ≤ 12*T.card) ∧
        (∀ w, OrderedBags g (fun x => ∃ M ∈ A, x ∈ support M) w → q < 4*w)) := by
  refine ⟨fun _ _ => mad_palette s d av,fun _ _ hk _ => width_palette s d av hk,?_⟩
  intro k q hk hq no
  obtain ⟨_,_,_,_,u,A,h,a⟩ := encoded_family s d av hk hq no
  have l := palette_room hk
  exact ⟨A,a,family_area s u h a,fun _ ord =>
    a.width s d (by omega) (fun M i x m => ⟨M,i,m⟩) ord⟩

theorem if_unbounded (u : ¬PositiveFour) {k q : ℕ} (hk : 1 ≤ k)
    (hq : palette (4*k) ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (g : V → V → Prop),
      Simple g ∧ AtMost g 4 ∧ Avoidable g ∧ ¬Free g q ∧ ∃ A, Family g k q A := by
  classical
  by_contra no
  have l := palette_room hk
  apply u
  refine ⟨q,by omega,?_⟩
  intro V v g s d a
  by_contra fail
  exact no ⟨V,v,inferInstance,g,s,d,a,fail,family_exists s d a hk hq fail⟩

end Quartic

