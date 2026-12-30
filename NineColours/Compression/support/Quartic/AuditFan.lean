import Quartic.Iterate

namespace Quartic.Fan
variable {V : Type} [Fintype V] {g : V → V → Prop}

/-- A counterexample to the 25-bound, if present, survives the reduction.
Positive feasibility is transferred by restriction, independently of its size. -/
theorem obstruction (s : Simple g) (d : AtMost g 4) (nt : Unique g)
    (nc : ∀ x, NoK4At g x) (lim : Limit g)
    {q : ℕ} (old : Free g q) (no : ¬Free g 25) :
    ∃ r, Keeps g r ∧ Limit r ∧ (∀ x, (angles r x).card ≠ 12) ∧ LocalStop r ∧
      Free r q ∧ ¬Free r 25 := by
  obtain ⟨r,w,b,u,t⟩ := reduce s d nt nc lim
  obtain ⟨c,p,y⟩ := old
  have sub := w.2.1
  exact ⟨r,w,b,u,t,⟨c,⟨fun e => p.sym (sub e),fun e f => p.inj (sub e) (sub f)⟩,
    fun _ _ _ _ e f h k => y (sub e) (sub f) (sub h) (sub k)⟩,
    fun f => no ((w.2.2 _ le_rfl).mpr f)⟩
end Quartic.Fan

#print axioms Quartic.Fan.exact_test
#print axioms Quartic.Fan.pins
#print axioms Quartic.Fan.shift
#print axioms Quartic.Fan.common
#print axioms Quartic.Fan.distinct
#print axioms Quartic.Fan.delete
#print axioms Quartic.Fan.chain
#print axioms Quartic.Fan.eraseSix
#print axioms Quartic.Fan.prune
#print axioms Quartic.Fan.reduce
#print axioms Quartic.Fan.obstruction
