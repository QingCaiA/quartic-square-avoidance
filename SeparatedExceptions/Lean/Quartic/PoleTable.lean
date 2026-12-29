import Quartic.PoleNetwork

namespace Quartic.B1
open Finset
noncomputable def high (p : Fin 3) : Fin 5 := ⟨p.val+2,by omega⟩
noncomputable def symb (i j : Fin 3) := (i.val+j.val)%3
noncomputable def dye (p i j : Fin 3) : Fin 5 :=
  if symb i j = 0 then 0 else if symb i j = 1 then 1 else high p

theorem dye_comm (p i j : Fin 3) : dye p i j = dye p j i := by
  unfold dye symb
  rw [Nat.add_comm]

theorem dye_inj : ∀ (p i j l : Fin 3), dye p i j = dye p i l → j = l := by decide

theorem dye_diff : ∀ p q : Fin 3, p ≠ q → ∀ i j, dye p i j ≠ high q := by decide

theorem dye_cover (p : Fin 3) {i j u w : Fin 3} (n : i ≠ j) (m : u ≠ w) :
    dye p i u = dye p j w ∨ dye p i w = dye p j u := by
  have ar : ∀ i j u w : Fin 3, i ≠ j → u ≠ w →
      symb i u = symb j w ∨ symb i w = symb j u := by decide
  unfold dye
  rcases ar i j u w n m with e|e
  · left; rw [e]
  right; rw [e]

namespace Blocks
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {x y z a b c : V} {r : Blocks g} {k : V → Fin 3} {t : V → V → Fin 3}
  {p : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}

structure Scheme (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (p : UnitId V → Fin 3) (q : UnitId V → UnitId V → Fin 3) : Prop where
  lab : r.Labels k t
  sw : Swatch r.Adj p q

namespace Scheme
variable (s : Scheme r k t p q)
include s

omit s in
noncomputable def tileInk (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3) (p : UnitId V → Fin 3)
    (x y : V) := dye (p (r.U x)) (k x) (t x y)

omit s in
noncomputable def ink (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (p : UnitId V → Fin 3) (q : UnitId V → UnitId V → Fin 3) (x y : V) : Fin 5 := by
  classical
  exact if y ∈ r.C x then tileInk r k t p x y else
    if x ∈ r.C y then tileInk r k t p y x else high (q (r.U x) (r.U y))

theorem sym (x y : V) : ink r k t p q x y = ink r k t p q y x := by
  classical
  by_cases i : y ∈ r.C x
  · by_cases j : x ∈ r.C y
    · simp only [ink,if_pos i,if_pos j,tileInk]
      by_cases e : r.C y = r.D x
      · rw [s.lab.own e,s.lab.own (r.opposite e).2.2.symm,r.oppU e,dye_comm]
      have m : r.Outer x y := ⟨i,e⟩
      have n : r.Outer y x := ⟨j,fun f => e (r.opposite f).2.2.symm⟩
      rw [s.lab.over m,s.lab.over n,s.lab.pin (r.receives m),s.lab.pin (r.receives n)]
      rfl
    simp only [ink,if_pos i,if_neg j]
  by_cases j : x ∈ r.C y
  · simp only [ink,if_neg i,if_pos j]
  simp only [ink,if_neg i,if_neg j,s.sw.sym (r.U x) (r.U y)]

omit s in
theorem common (q : UnitId V → UnitId V → Fin 3) (h : y ∈ r.C x) :
    ink r k t p q x y = dye (p (r.U x)) (k x) (t x y) := by
  classical
  simp only [ink,if_pos h,tileInk]

omit s in
theorem blank (h : r.Blank x y) : ink r k t p q x y = high (q (r.U x) (r.U y)) := by
  classical
  simp only [ink,if_neg h.1,if_neg h.2]

theorem spare_dye (h : z ∉ r.C x) :
    ∃ w, p (r.U x) ≠ w ∧ ink r k t p q x z = high w := by
  by_cases j : x ∈ r.C z
  · have m := r.asymm j h
    have z0 := s.lab.tip m h
    refine ⟨_,(s.sw.diff (r.local_edge m)).symm,?_⟩
    rw [s.sym,common q j,s.lab.over m,z0]
    rfl
  exact ⟨_,(s.sw.avoid _ _).symm,blank ⟨h,j⟩⟩

theorem proper : Proper g (ink r k t p q) := by
  refine ⟨fun {_ _} _ => s.sym _ _,?_⟩
  intro x y z i j e
  have mismatch {u w} (a : u ∈ r.C x) (b : w ∉ r.C x)
      (d : ink r k t p q x u = ink r k t p q x w) : False := by
    obtain ⟨_,ne,t0⟩ := s.spare_dye b
    rw [common q a,t0] at d
    exact dye_diff _ _ ne _ _ d
  by_cases m : y ∈ r.C x
  · by_cases n : z ∈ r.C x
    · rw [common q m,common q n] at e
      exact s.lab.col m n (dye_inj _ _ _ _ e)
    exact (mismatch m n e).elim
  by_cases n : z ∈ r.C x
  · exact (mismatch n m e.symm).elim
  exact r.spare i m j n

end Scheme
end Blocks
end Quartic.B1
