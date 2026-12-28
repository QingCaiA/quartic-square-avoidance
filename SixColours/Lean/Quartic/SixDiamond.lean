import Quartic.SixSingle
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z i j a b : V}
  {r : Six.Rows g p} {X Y : UnitId V}

theorem Mixed.cover (m : r.Mixed X) (n : r.Fork a) : r.Faces X a ∨ r.Faces X (r.mateOf a) := by
  obtain ⟨i,j,d,e,l⟩ := m
  have side {b} (u : r.Faces X b) (w : r.C a = r.C b) :
      r.Faces X a ∨ r.Faces X (r.mateOf a) := by
    by_cases h : a = b
    · exact .inl (h.symm ▸ u)
    right; rw [n.eq h w]; exact u
  rcases fullAt (r.forkDrop d.1) (r.forkDrop e.1) l n.adj with w|w
  · exact side d w
  exact side e w

theorem usedBoth (d : ¬r.Single) (n : r.Fork a) : ∃ X, r.Mixed X ∧ r.Faces X a := by
  apply Classical.byContradiction
  intro no
  have side {X} (m : r.Mixed X) : r.Faces X (r.mateOf a) :=
    (m.cover n).resolve_left (fun l => no ⟨_,m,l⟩)
  exact d (fun {_ _} i j => (side i).uniq (side j))

theorem Faces.mixed (o : r.Faces X a) (d : ¬r.Single) : r.Mixed X := by
  obtain ⟨Y,m,w⟩ := usedBoth d o.1
  exact w.uniq o ▸ m

theorem Mixed.incident (m : r.Mixed (r.U x)) (_n : r.Reg x) :
    ∃ y, r.Fork y ∧ r.Outer x y := by
  obtain ⟨a,b,k,l,d⟩ := m
  obtain ⟨y,u,o,i⟩ := k.2
  obtain ⟨z,_,q,j⟩ := l.2
  have t := between u o q (i.trans j.symm) (ne_of_apply_ne r.C d)
  rcases r.inU i.symm with e|e
  · exact ⟨_,k.1,r.outer_change o e.symm⟩
  exact ⟨_,l.1,r.outer_change q (t.2.trans e.symm)⟩

structure Diamond (r : Six.Rows g p) (f : V → Fin 6) (h : UnitId V → Fin 3)
    (a b : UnitId V → V) (k : V → Fin 3) (t : V → V → Fin 3) : Prop where
  many : ¬r.Single
  sp : r.Spine True f
  dif : ∀ ⦃X Y⦄, r.Adj X Y → h X ≠ h Y
  arms : ∀ ⦃U⦄, r.Mixed U → r.Faces U (a U) ∧ r.Faces U (b U) ∧ r.C (a U) ≠ r.C (b U) ∧
    ∀ ⦃z⦄, r.Faces U z → z = a U ∨ z = b U
  lab : r.Labels k t

namespace Diamond
variable {f : V → Fin 6} {h : UnitId V → Fin 3} {A B : UnitId V → V}
  {k : V → Fin 3} {t : V → V → Fin 3} (s : r.Diamond f h A B k t)

noncomputable def ink (r : Six.Rows g p) (f : V → Fin 6) (a : V) := f (r.mateOf a)

def turnAt (r : Six.Rows g p) (B : UnitId V → V) (C : Finset V) :=
  ∃ x, r.C x = C ∧ r.Mixed (r.U x) ∧ r.Outer x (B (r.U x))

noncomputable def rgb (r : Six.Rows g p) (f : V → Fin 6) (h : UnitId V → Fin 3)
    (A B : UnitId V → V) (U : UnitId V) : Fin 3 → Fin 6 := by
  classical
  exact if r.Mixed U then tri (ink r f (A U)) 0 (ink r f (B U)) else tri 0 1 (H (h U))

include s
theorem diff (m : r.Fork i) (n : r.Fork j) (e : r.C i ≠ r.C j) :
    ink r f i ≠ ink r f j ∧ f i ≠ ink r f j := by
  refine ⟨fun l => e (m.mate.2.trans ((congrArg r.C
    (s.sp.inj m.other.adj n.other.adj l)).trans n.mate.2.symm)),?_⟩
  exact fun l => e ((congrArg r.C (s.sp.inj m.adj n.other.adj l)).trans n.mate.2.symm)

theorem inject (U : UnitId V) : Function.Injective (rgb r f h A B U) := by
  classical
  rw [rgb]
  split
  · rename_i m
    obtain ⟨a,b,d,_⟩ := s.arms m
    exact triInj (s.sp.high a.1.other).1 (s.diff a.1 b.1 d).1 (s.sp.high b.1.other).1.symm
  exact triInj (by decide) (hn0 _).symm (hn1 _).symm

noncomputable def L : r.Latin := ⟨k,t,s.lab,turnAt r B,rgb r f h A B,fun _ _ => s.inject _⟩

theorem mixed (n : r.Reg x) (d : r.Fork y) (o : r.Outer x y) :
    r.Mixed (r.U x) ∧ (y = A (r.U x) ∨ y = B (r.U x)) := by
  have w : r.Faces (r.U x) y := ⟨d,x,n,o,rfl⟩
  have m := w.mixed s.many
  exact ⟨m,(s.arms m).2.2.2 w⟩

theorem turn (n : r.Reg x) (d : r.Fork y) (o : r.Outer x y) :
    s.L.flip (r.C x) ↔ y = B (r.U x) := by
  constructor
  · rintro ⟨z,e,_,w⟩
    rw [r.sameU e] at w
    exact r.outer_unique n o (r.outer_change w e)
  intro e
  exact ⟨_,rfl,(s.mixed n d o).1,e ▸ o⟩

theorem arm (n : r.Reg x) (d : r.Fork y) (o : r.Outer x y) :
    s.L.dye x y = if k x = 1 then ink r f y else
      (if y = A (r.U x) then ink r f (B (r.U x)) else ink r f (A (r.U x))) := by
  classical
  rw [s.L.outer n o]
  obtain ⟨m,i⟩ := s.mixed n d o
  have ne := ne_of_apply_ne r.C (s.arms m).2.2.1
  change rgb r f h A B _ (mix (twist (s.L.flip (r.C x)) (k x)) 2) = _
  rw [rgb,if_pos m]
  have test := s.turn n d o
  rcases i with l|l
  · rw [tw0 _ (mt test.mp (l.trans_ne ne)),if_pos l,l]
    rcases s.lab.small n o with u|u <;> rw [u] <;> rfl
  rw [if_neg (l.trans_ne ne.symm),l]
  rcases s.lab.small n o with u|u
  · rw [u,twflip _ (test.mpr l)]; rfl
  rw [u,tw1 _ (test.mpr l)]; rfl

theorem idle (n : ¬r.Mixed (r.U x)) : s.L.row x = k x := by
  have l : ¬s.L.flip (r.C x) := by
    rintro ⟨y,e,m,_⟩
    exact n (r.sameU e ▸ m)
  exact tw0 _ l _

theorem regular (n : r.Reg x) (d : r.Reg y) (o : r.Outer x y) :
    s.L.dye x y = if k x = 1 then 0 else H (h (r.U x)) := by
  classical
  have m : ¬r.Mixed (r.U x) := fun w => w.closed (r.link n d o)
  rw [s.L.outer n o,s.idle m]
  change rgb r f h A B _ (mix (k x) 2) = _
  rw [rgb,if_neg m]
  rcases s.lab.small n o with u|u <;> rw [u] <;> rfl

theorem tips (d : r.Inside x a) (nx : ¬r.Center x) (na : ¬r.Center a) (o : r.Outer x z) :
    s.L.dye x a = 0 := by
  classical
  obtain ⟨b,l⟩ := r.extOpp d.1 o d.2
  have tip {x y} (u : r.Reg x) (i : r.Outer x y) (m : ¬r.Center x) : k x = 0 :=
    s.lab.tip u i (fun e => (s.sp.fork (e ▸ i.1)).2 u) (fun w => m ⟨_,i,w⟩)
  rw [s.L.inside d]
  have kx := tip d.1 o nx
  have ka := tip d.rev.1 l na
  by_cases m : r.Mixed (r.U x)
  · have n : r.Mixed (r.U a) := d.eq ▸ m
    obtain ⟨y,hy,iy⟩ := m.incident d.1
    obtain ⟨w,hw,iw⟩ := n.incident d.rev.1
    have ne : y ≠ w := by
      intro e
      subst w
      obtain ⟨u,j,k⟩ := r.outerPin iy hy.1
      obtain ⟨v,f',q⟩ := r.outerPin iw hy.1
      exact d.1 (d.2.symm.trans (f'.symm.trans ((congrArg r.C (r.pinUnique q.flip k.flip)).trans j)))
    have a1 := s.turn d.1 hy iy
    have a2 := s.turn d.rev.1 hw iw
    obtain ⟨_,u⟩ := s.mixed d.1 hy iy
    obtain ⟨_,v⟩ := s.mixed d.rev.1 hw iw
    rw [← d.eq] at a2 v
    change rgb r f h A B (r.U x) (mix (twist (s.L.flip (r.C x)) (k x))
      (twist (s.L.flip (r.C a)) (k a))) = _
    rw [rgb,if_pos m,kx,ka]
    rcases u with u|u <;> rcases v with v|v
    · exact (ne (u.trans v.symm)).elim
    · rw [tw0 _ (mt a1.mp (fun m => ne (m.trans v.symm))),twflip _ (a2.mpr v)]; rfl
    · rw [twflip _ (a1.mpr u),tw0 _ (mt a2.mp (fun m => ne (u.trans m.symm)))]; rfl
    exact (ne (u.trans v.symm)).elim
  rw [s.idle m,s.idle (show ¬r.Mixed (r.U a) by rw [← d.eq]; exact m),kx,ka]
  change rgb r f h A B (r.U x) (mix 0 0) = _
  rw [rgb,if_neg m]; rfl

end Diamond
end Quartic.Six.Rows

