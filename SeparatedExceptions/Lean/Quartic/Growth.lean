import Quartic.Slice
namespace Quartic
open Finset
namespace Growth
variable {X : Type} [DecidableEq X] [Fintype X] {R : X → X → Prop}
  {x y z : X} {n D : ℕ}

/-- Number of vertices in the radius-n ball of a D-regular tree. -/
noncomputable def cap (D : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun n k => k + D * (D-1)^n)

theorem cap_step (D n : ℕ) : cap D (n+1) = cap D n + D * (D-1)^n := rfl

noncomputable def allTo (R : X → X → Prop) (x : X) : Finset X := by
  classical exact univ.filter (R x)

omit [DecidableEq X] in
theorem to_mem : y ∈ allTo R x ↔ R x y := by classical simp [allTo]

noncomputable def ball (R : X → X → Prop) (x : X) : ℕ → Finset X :=
  Nat.rec {x} (fun _ B => B ∪ B.biUnion (allTo R))

theorem ball_zero (R : X → X → Prop) (x : X) : ball R x 0 = {x} := rfl

theorem ball_step (R : X → X → Prop) (x : X) (n : ℕ) :
    ball R x (n+1) = ball R x n ∪ (ball R x n).biUnion (allTo R) := rfl

noncomputable def shell (R : X → X → Prop) (x : X) (n : ℕ) :=
  ball R x (n+1) \ ball R x n

theorem inside (h : y ∈ ball R x n) : y ∈ ball R x (n+1) := by
  rw [ball_step]
  exact mem_union_left _ h

theorem advance (h : y ∈ ball R x n) (e : R y z) : z ∈ ball R x (n+1) := by
  rw [ball_step]
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,h,to_mem.mpr e⟩)

theorem parent (h : z ∈ shell R x n) : ∃ y ∈ ball R x n, R y z := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  rw [ball_step] at u
  obtain ⟨y,m,k⟩ := mem_biUnion.mp ((mem_union.mp u).resolve_left v)
  exact ⟨y,m,to_mem.mp k⟩

theorem prev (h : z ∈ shell R x (n+1)) : ∃ y ∈ shell R x n, R y z := by
  obtain ⟨y,m,e⟩ := parent h
  exact ⟨y,mem_sdiff.mpr ⟨m,fun i => (mem_sdiff.mp h).2 (advance i e)⟩,e⟩

theorem shell_bound (sym : ∀ ⦃x y⦄, R x y → R y x)
    (deg : ∀ x, (allTo R x).card ≤ D) : (shell R x n).card ≤ D * (D-1)^n := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]
    apply le_trans _ (deg x)
    apply card_le_card
    intro z h
    obtain ⟨y,m,e⟩ := parent h
    rw [ball_zero,mem_singleton] at m
    exact to_mem.mpr (m ▸ e)
  | succ n ih =>
    let A (y : X) := allTo R y \ ball R x n
    have cost (y) (m : y ∈ shell R x n) : (A y).card ≤ D-1 := by
      obtain ⟨w,h,p⟩ := parent m
      have sub : A y ⊆ (allTo R y).erase w := by
        intro z hz
        obtain ⟨a,b⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun eq => b (eq.symm ▸ h),a⟩
      refine le_trans (card_le_card sub) ?_
      rw [card_erase_of_mem (to_mem.mpr (sym p))]
      exact Nat.sub_le_sub_right (deg y) _
    have sub : shell R x (n+1) ⊆ (shell R x n).biUnion A := by
      intro z h
      obtain ⟨y,m,t⟩ := prev h
      exact mem_biUnion.mpr ⟨y,m,mem_sdiff.mpr
        ⟨to_mem.mpr t,fun k => (mem_sdiff.mp h).2 (inside k)⟩⟩
    have sum : ∑ y ∈ shell R x n, (A y).card ≤ ∑ _y ∈ shell R x n, (D-1) := sum_le_sum cost
    have mul (a b : ℕ) : a • b = a*b := by
      induction a with
      | zero => simp
      | succ a ih => rw [succ_nsmul, ih, Nat.succ_mul]
    rw [sum_const,mul] at sum
    rw [pow_succ,← Nat.mul_assoc]
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum.trans (Nat.mul_le_mul_right _ ih)))

theorem ball_bound (sym : ∀ ⦃x y⦄, R x y → R y x)
    (deg : ∀ x, (allTo R x).card ≤ D) : (ball R x n).card ≤ cap D n := by
  induction n with
  | zero => simp [ball,cap]
  | succ n ih =>
    have sub : ball R x (n+1) ⊆ ball R x n ∪ shell R x n := by
      intro z hz
      by_cases k : z ∈ ball R x n
      · exact mem_union_left _ k
      exact mem_union_right _ (mem_sdiff.mpr ⟨hz,k⟩)
    rw [cap_step]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ih (shell_bound sym deg)))

def Reach (R : X → X → Prop) (x y : X) :=
  ∀ P : X → Prop, P x → (∀ ⦃a b⦄, R a b → P a → P b) → P y

omit [DecidableEq X] [Fintype X] in
theorem Reach.step (e : R x y) : Reach R x y := fun _ i u => u e i

omit [DecidableEq X] [Fintype X] in
theorem equiv (sym : ∀ ⦃x y⦄, R x y → R y x) : Equivalence (Reach R) := by
  have refl (x) : Reach R x x := fun _ i _ => i
  have trans {a b c} (u : Reach R a b) (v : Reach R b c) : Reach R a c :=
    fun P i k => v P (u P i k) k
  exact ⟨refl,fun {x y} p => p (fun b => Reach R b x) (refl x)
    (fun {_ _} t u => trans (Reach.step (sym t)) u),fun a b => trans a b⟩

theorem stopped (stop : ∀ z, z ∉ shell R x n) (p : Reach R x y) : y ∈ ball R x n := by
  have base : x ∈ ball R x n := by
    clear stop
    induction n with
    | zero => simp [ball]
    | succ n ih => exact inside ih
  apply p (fun b => b ∈ ball R x n) base
  exact fun {_ b} e k => Classical.byContradiction
    (fun h => stop b (mem_sdiff.mpr ⟨advance k e,h⟩))

end Growth
end Quartic
