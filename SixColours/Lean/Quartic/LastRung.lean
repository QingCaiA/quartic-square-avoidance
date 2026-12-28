import Quartic.Directions

namespace Quartic
open Finset Growth Exchange
namespace Comb
variable {n k j m : ℕ} {x y z t : V n}

theorem next_label (h : Quad graph x y z t) (ne : (colour x y).2 ≠ ∅) :
    colour y z = ((colour x y).1,∅) := by
  have zero : (colour y z).2 = ∅ :=
    Classical.byContradiction fun a => ne ((colours h).2.mpr a)
  apply Prod.ext _ zero
  obtain ⟨i,p,q,u,v,f,rfl,rfl,rfl,rfl⟩ := local_square h
  rw [read_pair _ f.a,read_pair _ f.b]

theorem rung_label (L : Strip (graph (n := n)) m) (hm : 2 ≤ m) :
    (colour (L.v m false) (L.v m true)).2 = ∅ := by
  let i := (m : ℤ)-1
  have x : Quad graph (L.v i false) (L.v i true) (L.v m true) (L.v m false) := by
    have e := L.rail i (by unfold i; omega) (by unfold i; omega)
    rw [show i+1 = m by unfold i; omega] at e
    refine ⟨L.rung i (by unfold i; omega) (by unfold i; omega),e _,
      simple.2 _ _ (L.rung _ (by omega) (by omega)),simple.2 _ _ (e _),?_,?_⟩ <;>
      intro h <;> have w := (L.inj (by unfold i; omega) (by unfold i; omega)
        (by omega) (by omega) h).1 <;> unfold i at w <;> omega
  have y : Quad graph (L.v i false) (L.v i true) (L.v (i-1) true) (L.v (i-1) false) := by
    have e := L.rail (i-1) (by unfold i; omega) (by unfold i; omega)
    rw [Int.sub_add_cancel] at e
    refine ⟨x.a,simple.2 _ _ (e _),
      simple.2 _ _ (L.rung _ (by unfold i; omega) (by unfold i; omega)),e _,?_,?_⟩ <;>
      intro h <;> have w := (L.inj (by unfold i; omega) (by unfold i; omega)
        (by unfold i; omega) (by unfold i; omega) h).1 <;> omega
  rw [proper.sym (simple.2 _ _ x.c),← (colours x).1]
  by_contra bad
  have eq := proper.inj x.b y.b ((next_label x bad).trans (next_label y bad).symm)
  have w := (L.inj (by omega) (by omega) (by unfold i; omega) (by unfold i; omega) eq).1
  unfold i at w
  omega

theorem opposite_read (h : graph x y) (l : graph z t)
    (e : ({x,y} : Edge (V n)) = {z,t}) : colour x y = colour z t :=
  proper_sets simple proper h l e

/-- The directional test fails at the last rung of every long strip. -/
theorem blocked (L : Strip (graph (n := n)) m) (hm : 2 ≤ m) (hj : 1 ≤ j) :
    ¬Guard graph j (rungAt L m) := by
  obtain ⟨F,h⟩ := coded (n := n)
  rintro (w|⟨x,y,z,t,p,e,D,_,endp,_⟩)
  · exact (both h).no_twist w
  have a := L.rung m (by omega) (by omega)
  have b := D.rung (4*j+1 : ℕ) (by omega) (by omega)
  have g : (colour x y).2 = ∅ := by
    rcases e with e|e
    · rw [← opposite_read a p.a e]
      exact rung_label L hm
    rw [(colours p).1,← opposite_read a p.c e]
    exact rung_label L hm
  apply (colours p).2.mp g
  rw [← opposite_read b p.b endp]
  exact rung_label D (by omega)

theorem no_tip (hk : 1 ≤ k) (hj : 1 ≤ j) (x : V n) : ¬StrongTip graph k j x := by
  rintro ⟨L,_,_,h⟩
  exact blocked L (by omega) hj (h (4*k+1 : ℕ) (by omega) (by omega))

theorem compressed : Free (graph (n := n)) (budget 1 1) := by
  apply strip_test simple bound possible (by decide) (by decide)
  intro L _ a
  exact blocked L (by decide) (by decide : 1 ≤ 1) (a (5 : ℕ) (by decide) (by decide))

end Comb
end Quartic

