import Quartic.PackResult
namespace Quartic.Pack
open Finset
variable {V : Type} [Fintype V] {g : V → V → Prop} {k : ℕ}

/- If two colours never meet we can identify them. -/
omit [Fintype V] in
theorem contracts {c : V → V → Fin (k+1)} (t : Proper g c) (ok : Safe g c)
    {i j : Fin (k+1)} (d : i ≠ j)
    (n : ¬∃ x y z, g x y ∧ g x z ∧ c x y = i ∧ c x z = j) :
    Free g k := by
  let A := {x : Fin (k+1) // x ≠ j}
  have eq : Fintype.card A = k := by
    unfold A; rw [Fintype.card_subtype_compl (fun x => x = j)]
    simp
  let b := Fintype.equivFinOfCardEq eq
  let f (x : Fin (k+1)) : A := if e : x = j then ⟨i,d⟩ else ⟨x,e⟩
  refine ⟨fun x y => b (f (c x y)),⟨fun {_ _} a => congrArg (fun l => b (f l)) (t.sym a),?_⟩,?_⟩
  · intro x y z a u e
    have h := congrArg Subtype.val (b.injective e)
    dsimp only [f] at h
    split_ifs at h with l r r
    · exact t.inj a u (l.trans r.symm)
    · exact (n ⟨x,z,y,u,a,Eq.symm h,l⟩).elim
    · exact (n ⟨x,y,z,a,u,h,r⟩).elim
    exact t.inj a u h
  exact fun _ _ _ _ a l u r n m => (ok a l u r n m).imp
    (congrArg (fun x => b (f x))) (congrArg (fun x => b (f x)))

theorem countPairs {c : V → V → Fin (k+1)} (t : Proper g c) (ok : Safe g c)
    (fail : ¬Free g k) (d : AtMost g 4) : (k+1)*k ≤ 12 * Fintype.card V := by
  classical
  let F (x) := ((univ.filter (g x)).image (c x)).offDiag
  have small (x) (_ : x ∈ univ) : (F x).card ≤ 12 := by
    have h : ((univ.filter (g x)).image (c x)).card ≤ 4 :=
      card_image_le.trans (d x _ (fun _ m => (mem_filter.mp m).2))
    unfold F
    rw [offDiag_card]
    generalize ((univ.filter (g x)).image (c x)).card = l at *
    have a : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    rcases a with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : (univ : Finset (Fin (k+1))).offDiag ⊆ univ.biUnion F := by
    rintro ⟨i,j⟩ h
    have ex : ∃ x y z, g x y ∧ g x z ∧ c x y = i ∧ c x z = j := by
      apply Classical.byContradiction
      exact fun n => fail (contracts t ok (mem_offDiag.mp h).2.2 n)
    obtain ⟨x,y,z,a,b,rfl,rfl⟩ := ex
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_offDiag.mpr
      ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩,
       mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩,(mem_offDiag.mp h).2.2⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul univ F 12 small)
  rw [offDiag_card,card_univ,Fintype.card_fin,Nat.mul_succ, Nat.add_sub_cancel,card_univ,mul_comm _ 12] at h
  exact h

theorem area (s : Simple g) (d : AtMost g 4) (a : Avoidable g)
    (b : 12 * Fintype.card V < (k+1)*k) : Free g k := by
  classical
  have e : ∃ q, Free g (q+1) := by
    obtain ⟨q,l,w⟩ := (finite_palette s d).mp a
    exact ⟨q,enlarge (by omega) w⟩
  let n := Nat.find e
  have m : Free g (n+1) := Nat.find_spec e
  by_cases h : n+1 ≤ k
  · exact enlarge h m
  have p : n > 0 := by
    by_cases j : k = 0
    · simp [j] at b
    omega
  have fail : ¬Free g n := by
    intro f
    have l : Free g ((n-1)+1) := by rw [Nat.sub_add_cancel p]; exact f
    exact Nat.find_min e (show n-1 < n by omega) l
  obtain ⟨c,t,w⟩ := m
  have l := countPairs t w fail d
  exact (not_le_of_gt b ((Nat.mul_le_mul (by omega : k+1 ≤ n+1) (by omega : k ≤ n)).trans l)).elim
end Quartic.Pack
