import Quartic.Crossing
namespace Quartic
open Finset Growth
namespace Exchange
variable {V : Type} [DecidableEq V] [Fintype V] {g r : V → V → Prop}
  {k j q w : ℕ} {W : V → Prop}

theorem obstruction (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hq : budget k j ≤ q) (fail : ¬Free g q) :
    ∃ r, Below r g ∧ Critical r q ∧ (∃ R, Best r R) ∧
      ∀ R, Best r R → ∃ A ⊆ parts r (cell R), Family g k q A ∧
        (∀ M ∈ A, ∀ e ∈ M, Guard g j e) ∧
        (∀ M ∈ A, ∀ x ∈ support M, StrongTip g k j x) ∧
        (∀ M ∈ A, ∀ X ⊆ M, Clash (close r R X) ∨
          2*(X.card*(M.card-X.card)) ≤ (pairs (close r R X) \ pairs R).card) := by
  obtain ⟨r,sub,u⟩ := extract s d av fail
  refine ⟨r,sub,u,best_exists u.1 u.2.2.1,?_⟩
  intro R a
  obtain ⟨A,h,b,t,v⟩ := strengthened u sub a hk hj hq
  refine ⟨A,h,b,t,v,?_⟩
  intro M m X i
  obtain ⟨e,l⟩ := (part_nonempty (h m)).1
  have eq := (a.actual (h m) l).2
  have p := cut_law u.1 a (e := e) (X := X) (eq.symm ▸ i)
  rwa [eq] at p

theorem guarded_width (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hj : 1 ≤ j)
    (sub : ∀ x, StrongTip g k j x → W x) (ord : OrderedBags g W w) :
    Free g (max (budget k j) (4*w)) := by
  by_contra fail
  obtain ⟨_,_,_,⟨R,b⟩,all⟩ := obstruction s d av hk hj (le_max_left _ _) fail
  obtain ⟨A,_,a,_,inc,_⟩ := all R b
  have pos : 0 < budget k j := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have := a.width s d (by omega) (fun _ m _ i => sub _ (inc _ m _ i)) ord
  omega

theorem guarded_area (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hq : budget k j ≤ q)
    (T : Finset V) (sub : ∀ x, StrongTip g k j x → x ∈ T)
    (small : 12*T.card < (q+1)*q) : Free g q := by
  by_contra fail
  obtain ⟨_,_,u,⟨R,b⟩,all⟩ := obstruction s d av hk hj hq fail
  obtain ⟨A,h,a,_,inc,_⟩ := all R b
  exact (not_le_of_gt small) (family_area s u h a T (fun _ m _ i => sub _ (inc _ m _ i)))

theorem strip_test (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hj : 1 ≤ j)
    (stop : ∀ L : Strip g (4*k+1), LocalWitness k L →
      (∀ i : ℤ, 0 ≤ i → i ≤ ↑(4*k+1 : ℕ) → Guard g j (rungAt L i)) → False) :
    Free g (budget k j) := by
  by_contra fail
  obtain ⟨_,_,_,⟨R,b⟩,all⟩ := obstruction s d av hk hj le_rfl fail
  obtain ⟨A,h,a,_,inc,_⟩ := all R b
  have pos : 0 < budget k j := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  obtain ⟨M,m⟩ := a.hard.some pos
  obtain ⟨x,i⟩ := (part_nonempty (h m)).2
  obtain ⟨L,t,_,v⟩ := inc M m x i
  exact stop L t v

end Exchange
end Quartic

