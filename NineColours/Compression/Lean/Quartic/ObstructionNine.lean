import Quartic.ConflictNine

namespace Quartic.Core
variable {V C : Type} {g : V → V → Prop} {c : V → V → C}

/-- Three squares x-a-u-b, x-b-v-d, x-d-w-a.
Even allowing the original colours to change, the two cross equalities
among the first four outer edges cannot both survive. -/
theorem cornerTrap (s : Simple g) (p : Proper g c) (safe : Safe g c)
    {x a b d u v w : V}
    (xa : g x a) (xb : g x b) (xd : g x d)
    (au : g a u) (bu : g b u) (bv : g b v) (dv : g d v)
    (dw : g d w) (aw : g a w)
    (xu : x ≠ u) (xv : x ≠ v) (xw : x ≠ w)
    (ab : a ≠ b) (bd : b ≠ d) (da : d ≠ a)
    (uw : u ≠ w) (vw : v ≠ w)
    (first : c a u = c b v) (second : c b u = c d v) : False := by
  have left : c x a = c d v := by
    rcases safe xa au (s.2 _ _ bu) (s.2 _ _ xb) xu ab with h|h
    · exact h.trans ((p.sym bu).symm.trans second)
    exact (xv.symm (p.inj bv (s.2 _ _ xb) (first.symm.trans h))).elim
  have right : c x d = c a u := by
    rcases safe xb bv (s.2 _ _ dv) (s.2 _ _ xd) xv bd with h|h
    · exact (ab (p.inj xa xb (left.trans ((p.sym dv).trans h.symm)))).elim
    exact (p.sym xd).trans (h.symm.trans first.symm)
  rcases safe xd dw (s.2 _ _ aw) (s.2 _ _ xa) xw da with h|h
  · exact uw (p.inj au aw (right.symm.trans (h.trans (p.sym aw).symm)))
  exact vw (p.inj dv dw (left.symm.trans ((p.sym xa).trans h.symm)))

end Quartic.Core

#print axioms Quartic.Core.ranked
#print axioms Quartic.Core.fixedChoice
#print axioms Quartic.Core.ordered
#print axioms Quartic.Core.erase9
#print axioms Quartic.Core.pair9
#print axioms Quartic.Core.descend
#print axioms Quartic.Core.finish9
#print axioms Quartic.Core.cost
#print axioms Quartic.Core.parity
#print axioms Quartic.Core.repeated
#print axioms Quartic.Core.Ledger.average
#print axioms Quartic.Core.few
#print axioms Quartic.Core.remove
#print axioms Quartic.Core.greedy
#print axioms Quartic.Core.compress
#print axioms Quartic.Core.main9
#print axioms Quartic.Core.cornerTrap
