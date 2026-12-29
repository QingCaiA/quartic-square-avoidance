import Quartic.SixBridge
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}
  {f : V → Fin 6} {h w : UnitId V → Fin 6} {X Y : UnitId V}

structure Plain (r : Six.Rows g p) (f : V → Fin 6) (h w : UnitId V → Fin 6) : Prop where
  sp : r.Spine False f
  pos : ∀ X, h X ≠ 0 ∧ w X ≠ 0 ∧ w X ≠ h X
  dif : ∀ ⦃X Y⦄, r.Adj X Y → h X ≠ h Y ∧ w X = 1
  face : ∀ ⦃X a⦄, r.Faces X a → h X ≠ f a ∧ w X ≠ f a ∧ h X ≠ f (r.mateOf a)
  single : ∀ ⦃X Y⦄, r.Mixed X → r.Mixed Y → X = Y
  mix : ∀ ⦃X⦄, r.Mixed X → h X = 1
  usual : ∀ ⦃X⦄, ¬r.Mixed X → w X = 1
  miss : ∀ ⦃x⦄, r.Weak x → f x ≠ 0 ∧ f x ≠ h (r.U x) ∧ f x ≠ w (r.U x)
  close : ∀ ⦃x y a⦄, r.Weak x → r.Weak y → r.Dart x a → r.Inside y a → h (r.U x) = f y

namespace Plain
variable (s : r.Plain f h w) {k : V → Fin 3} {t : V → V → Fin 3} (u : r.Labels k t)

noncomputable def L : r.Latin :=
  ⟨k,t,u,fun _ => False,fun X => tri 0 (w X) (h X),fun _ _ =>
    triInj (s.pos _).2.1.symm (s.pos _).1.symm (s.pos _).2.2⟩

include s u

theorem pin (n : r.Reg x) (i : r.Pin x y) : (s.L u).dye x y = 0 := by
  rw [(s.L u).outer n i.1,(s.L u).center n i.center,tw0 _ (by exact id)]; rfl

theorem dart (n : r.Reg x) (i : r.Dart x y) : (s.L u).dye x y = h (r.U x) := by
  rw [(s.L u).outer n i.outer,(s.L u).point n i,tw0 _ (by exact id)]; rfl

theorem centers (d : r.Inside a b) (i : r.Center a) (j : r.Center b) :
    (s.L u).dye a b = h (r.U a) := by
  rw [(s.L u).inside d,(s.L u).center d.1 i,(s.L u).center d.rev.1 j,tw0 _ (by exact id),tw0 _ (by exact id)]; rfl

theorem tipZero (d : r.Inside x a) (o : ¬r.Center x) (i : r.Outer x z) : (s.L u).row x = 0 := by
  have n : z ≠ p := fun t => (s.sp.fork (t ▸ i.1)).2 d.1
  have j : r.Dart x z := ⟨i.1,fun k => o ⟨_,i,k⟩,n⟩
  rw [(s.L u).point d.1 j,tw0 _ (by exact id)]

theorem regular {x y : V} (m : r.Adj (r.U x) (r.U y)) : (s.L u).Excludes x (h (r.U y)) := by
  have t := s.dif m
  have l := (s.dif (r.simple.2 _ _ m)).2
  exact triMiss (s.pos _).1.symm (by rw [t.2,← l]; exact (s.pos _).2.2) t.1

theorem free [Fintype V] : Free g 6 := by
  suffices r.Bridge False f (s.L u) from this.free
  refine ⟨s.sp,fun _ => ⟨0,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y n m o; rw [s.pin u n o,s.pin u m o.flip]
  · intro x y n _ o; rw [s.pin u n o]; simp [gate]
  · intro x y n m o; rw [s.dart u n o]
    exact s.regular u (r.simple.2 _ _ (r.link n m o.outer))
  · intro x y n m o
    have d := s.face (Faces.into n m o)
    simp only [sent,if_false]
    exact triMiss (s.sp.high n.other).1.symm d.2.1 d.1
  · intro x y z n m o _
    have d := s.face (show r.Faces (r.U x) y from ⟨m,x,n,o.outer,rfl⟩)
    rw [s.dart u n o]
    simp only [forkInk,gate,sent,if_false]
    split_ifs <;> first | exact d.1.symm | exact (s.pos _).1.symm | exact d.2.2.symm
  · intro x a b y e o
    rw [s.centers u o.t o.i.center o.j.center]
    exact s.regular u (r.link e.reg o.t.1 o.i.outer)
  · intro x a b y e o
    have i := o.faces e
    by_cases m : r.Mixed (r.U x)
    · have l : ¬r.Mixed (r.U y) := fun k => o.far e (s.single m k)
      obtain ⟨_,t,_⟩ := o.j.center
      obtain ⟨z,p'⟩ := r.extOpp o.t.rev.1 t o.t.rev.2
      left
      rw [s.dart u e.reg o.i,s.mix m,(s.L u).inside o.t,s.tipZero u o.t e.rev.free p',
        (s.L u).center o.t.rev.1 o.j.center,tw0 _ (by exact id)]
      change 1 = w (r.U y)
      exact (s.usual l).symm
    right
    simp only [sent,if_false]
    exact triMiss (s.sp.high o.fork.other).1.symm
      (by rw [s.usual m]; exact (s.sp.high o.fork.other).2.symm) (s.face i.1).2.2
  · exact fun {_ _} i j n => (n (s.single i j)).elim
  · intro x a z d i j o
    obtain ⟨b,l⟩ := r.extOpp d.1 o d.2
    rw [(s.L u).inside d,s.tipZero u d i o,s.tipZero u d.rev j l]; rfl
  · intro x i
    obtain ⟨d,e,l⟩ := s.miss i
    exact triMiss d.symm l.symm e.symm
  intro x y a i j d o
  rw [s.dart u i.reg d]; exact s.close i j d o

end Plain
end Quartic.Six.Rows

