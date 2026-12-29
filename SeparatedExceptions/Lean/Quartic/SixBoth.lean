import Quartic.SixDiamond
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z i j a b : V}
  {r : Six.Rows g p} {X Y : UnitId V}

namespace Diamond
variable {f : V → Fin 6} {h : UnitId V → Fin 3} {A B : UnitId V → V}
  {k : V → Fin 3} {t : V → V → Fin 3} (s : r.Diamond f h A B k t)
include s
theorem noWeak (d : r.Weak x) : False :=
  s.many (fun {_ _} m => (d.noMix m).elim)

theorem absent (m : r.Mixed (r.U x)) : s.L.Excludes x 1 := by
  classical
  intro i
  obtain ⟨l,n,_⟩ := s.arms m
  change rgb r f h A B _ i ≠ _
  rw [rgb,if_pos m]
  exact triMiss (s.sp.high l.1.other).2 (by decide) (s.sp.high n.1.other).2 _

theorem neighboring (e : r.Adj (r.U x) (r.U y)) : s.L.Excludes x (H (h (r.U y))) := by
  classical
  intro i
  change rgb r f h A B _ i ≠ _
  rw [rgb,if_neg (show ¬r.Mixed (r.U x) from fun m => m.closed e)]
  exact triMiss (hn0 _).symm (hn1 _).symm (fun d => s.dif e (hinj d)) _

theorem foreign (n : r.Reg x) (m : r.Fork y) (o : r.Dart x y) (_w : z ∈ r.C y) :
    r.forkInk True f y z ≠ s.L.dye x y := by
  classical
  have safe {u} (i : r.Fork u) (e : r.C y ≠ r.C u) : r.forkInk True f y z ≠ ink r f u := by
    obtain ⟨l,d⟩ := s.diff m i e
    simp only [forkInk,gate,sent,if_true]
    split_ifs
    · exact d
    · exact l
    exact (s.sp.high i.other).2.symm
  rw [s.arm n m o.outer,s.lab.tip n o.outer o.2.2 o.2.1,if_neg (by decide : (0 : Fin 3) ≠ 1)]
  obtain ⟨h,k⟩ := s.mixed n m o.outer
  obtain ⟨i,j,d,_⟩ := s.arms h
  rcases k with l|l
  · rw [if_pos l]; exact safe j.1 ((congrArg r.C l).trans_ne d)
  rw [if_neg (l.trans_ne (ne_of_apply_ne r.C d.symm))]
  exact safe i.1 ((congrArg r.C l).trans_ne d.symm)

theorem free [Fintype V] : Free g 6 := by
  classical
  suffices r.Bridge True f s.L from this.free
  refine ⟨s.sp,?_,?_,?_,?_,?_,fun {_ _ _} => s.foreign,?_,?_,fun {_ _} _ _ _ => trivial,
    fun {_ _ _} => s.tips,?_,?_⟩
  · intro X
    by_cases l : r.Mixed X
    · exact ⟨1,by change rgb r f h A B X 1 = (0 : Fin 6); rw [rgb,if_pos l]; rfl⟩
    exact ⟨0,by change rgb r f h A B X 0 = (0 : Fin 6); rw [rgb,if_neg l]; rfl⟩
  · intro x y n m o
    rw [s.regular n m o.1,s.regular m n o.flip.1,s.lab.pin n o.center,s.lab.pin m o.flip.center,if_pos rfl,if_pos rfl]
  · intro x y n d o
    rw [s.arm n d o.1,s.lab.pin n o.center,if_pos rfl]
    simp [gate,ink]
  · intro x y n m o
    rw [s.regular n m o.outer,s.lab.tip n o.outer o.2.2 o.2.1,if_neg (by decide : (0 : Fin 3) ≠ 1)]
    exact s.neighboring (r.simple.2 _ _ (r.link n m o.outer))
  · intro x y n m o
    rw [sent,if_pos trivial]; exact s.absent ((Faces.into n m o).mixed s.many)
  · intro x a b y e o
    have adj := r.link e.reg o.t.1 o.i.outer
    have m : ¬r.Mixed (r.U a) := fun l => l.closed (r.simple.2 _ _ adj)
    have d : ¬r.Mixed (r.U b) := o.t.eq ▸ m
    rw [s.L.inside o.t,s.idle m,s.idle d,s.lab.pin o.t.1 o.i.center,s.lab.pin o.t.rev.1 o.j.center]
    have w : s.L.rgb (r.U a) (mix 1 1) = H (h (r.U a)) := by
      change rgb r f h A B (r.U a) (mix 1 1) = _
      rw [rgb,if_neg m]; rfl
    rw [w]; exact s.neighboring adj
  · intro x a b y e o
    right
    rw [sent,if_pos trivial]
    exact s.absent ((o.faces e).1.mixed s.many)
  · intro x d; exact (s.noWeak d).elim
  intro x _ _ d; exact (s.noWeak d).elim

end Diamond

theorem diamondFree [Fintype V] (no : ∀ ⦃x⦄, p ∈ r.C x → r.Fork x)
    (_e : r.Fork a) (d : ¬r.Single) : Free g 6 := by
  classical
  obtain ⟨f,inj⟩ := r.marks
  have sp : r.Spine True (fun x => hi (f x)) := by
    refine ⟨no,fun {_ _} i j m => inj i j (hiInj m),fun {_} _ => hiLow _,?_⟩
    intro x y n m o _
    obtain ⟨_,_,w⟩ := usedBoth d m
    obtain ⟨u,j,k,_⟩ := w.pin
    obtain ⟨b,l,t⟩ := r.outerPin o m.1
    exact n.2 (r.regSame j ((congrArg r.C (r.pinUnique k.flip t.flip)).trans l))
  obtain ⟨h,v⟩ := B1.chooseThree r.simple r.degree univ
  have ex (X) : ∃ i j, r.Mixed X → r.Faces X i ∧ r.Faces X j ∧ r.C i ≠ r.C j ∧
      ∀ ⦃z⦄, r.Faces X z → z = i ∨ z = j := by
    by_cases m : r.Mixed X
    · obtain ⟨i,j,k⟩ := m.two; exact ⟨_,_,fun _ => k⟩
    exact ⟨a,a,fun w => (m w).elim⟩
  choose A B u using ex
  obtain ⟨k,t,l⟩ := r.labels
  exact (show r.Diamond (fun x => hi (f x)) h A B k t from
    ⟨d,sp,fun {_ _} => v _ (mem_univ _) _ (mem_univ _),fun {_} => u _,l⟩).free
end Quartic.Six.Rows

