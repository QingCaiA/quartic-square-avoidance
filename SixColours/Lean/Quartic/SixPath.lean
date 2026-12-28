import Quartic.SixLatin
namespace Quartic.Six.Rows
open Finset B1 Neon
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x z a b i j k l : V}
  {r : Six.Rows g p} {h : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}
  {u : V → Fin 3} {t : V → V → Fin 3}

noncomputable def hues (X Y : UnitId V) (h : UnitId V → Fin 3) (U : UnitId V) :=
  if U = X then tri 5 1 (high (h U) |>.castSucc) else
  if U = Y then tri 0 (high (h U) |>.castSucc) 5 else tri 0 1 (high (h U) |>.castSucc)

noncomputable def H (a : Fin 3) : Fin 6 := (high a).castSucc

theorem hn0 : ∀ x, H x ≠ 0 := by decide
theorem hn1 : ∀ x, H x ≠ 1 := by decide
theorem hn5 : ∀ x, H x ≠ 5 := by decide
theorem hinj : Function.Injective H := by unfold Function.Injective; decide

theorem hueInj (X Y : UnitId V) (h : UnitId V → Fin 3) (U) : Function.Injective (hues X Y h U) := by
  unfold hues
  split
  · exact triInj (by decide) (hn5 _).symm (hn1 _).symm
  split
  · exact triInj (hn0 _).symm (by decide) (hn5 _)
  exact triInj (by decide) (hn0 _).symm (hn1 _).symm

theorem hueMiss (X Y : UnitId V) (h : UnitId V → Fin 3) (U)
    (v : Fin 3) (n : h U ≠ v) (z : Fin 3) : hues X Y h U z ≠ H v := by
  have m : H (h U) ≠ H v := fun e => n (hinj e)
  unfold hues
  split
  · exact triMiss (hn5 _).symm (hn1 _).symm m _
  split
  · exact triMiss (hn0 _).symm m (hn5 _).symm _
  exact triMiss (hn0 _).symm (hn1 _).symm m _

structure Path (r : Six.Rows g p) (x z a b : V) (h : UnitId V → Fin 3)
    (q : UnitId V → UnitId V → Fin 3) (u : V → Fin 3) (t : V → V → Fin 3) : Prop where
  ends : r.Ends x z
  diff : r.U x ≠ r.U z
  start : r.Inside x a
  pin : r.Pin a b
  far : r.U b ≠ r.U z
  sw : Swatch r.Adj h q
  sep : h (r.U x) ≠ h (r.U z)
  lab : r.Labels u t

namespace Path
variable (s : r.Path x z a b h q u t)
noncomputable def board : r.Latin :=
  ⟨u,t,s.lab,fun S => S = r.C b,hues (r.U x) (r.U b) h,fun _ _ => hueInj _ _ _ _⟩

include s
theorem xy : r.U x ≠ r.U b := s.start.eq.trans_ne (r.different s.pin.1)

theorem next (o : r.Outer i j) (n : j ≠ p) (e : r.U i = r.U x) : r.C j = r.C b := by
  have m := endSide s.ends.first o n e
  have f := m.2.trans s.start.2.symm
  exact congrArg r.C (r.outer_unique m.rev.1 o (r.outer_change s.pin.1 f.symm))

theorem toward (o : r.Outer i j) (n : j ≠ p) : r.C i = r.C b ↔ r.U j = r.U x := by
  constructor
  · intro e
    have eq := r.outer_unique (s.ends.reg (r.np o.1)) o (r.outer_change s.pin.flip.1 e.symm)
    exact (congrArg r.U eq).trans s.start.eq.symm
  intro e
  obtain ⟨l,m,f⟩ := r.turn o n
  exact f.symm.trans (s.next m (r.transfer (r.np o.1) f.symm) e)

theorem shared (o : r.Pin i j) :
    s.board.dye i j = if r.U i = r.U x ∨ r.U j = r.U x then 5 else 0 := by
  have n := s.ends.reg o.live
  rw [s.board.outer n o.1,s.board.center n o.center]
  change hues (r.U x) (r.U b) h (r.U i) (mix (twist (r.C i = r.C b) 1) 2) = _
  by_cases e : r.C i = r.C b
  · rw [tw1 _ e,if_pos (Or.inr ((s.toward o.1 o.flip.live).mp e))]
    rw [hues,r.sameU e,if_neg s.xy.symm,if_pos rfl]
    rfl
  have d := mt (s.toward o.1 o.flip.live).mpr e
  rw [tw0 _ e]
  by_cases m : r.U i = r.U x
  · rw [if_pos (Or.inl m),hues,if_pos m]; rfl
  rw [if_neg (not_or.mpr ⟨m,d⟩),hues,if_neg m]
  split <;> rfl

theorem outside (o : r.Dart i j) (_w : k ∈ r.C j) : s.board.dye j k ≠ s.board.dye i j := by
  have n := s.ends.reg (r.np o.1)
  have m := s.ends.reg o.2.2
  rw [s.board.outer n o.outer,s.board.point n o]
  change hues (r.U x) (r.U b) h (r.U j) (mix (s.board.row j) (s.board.num j k)) ≠
    hues (r.U x) (r.U b) h (r.U i) (mix (twist (r.C i = r.C b) 0) 2)
  by_cases t0 : r.C i = r.C b
  · have l := (s.toward o.outer o.2.2).mp t0
    rw [twflip _ t0,hues,if_pos l,hues,if_neg ((r.sameU t0).trans_ne s.xy.symm),if_pos (r.sameU t0)]
    exact triMiss (by decide : (5 : Fin 6) ≠ 0) (by decide) (hn0 _) _
  rw [tw0 _ t0]
  by_cases l : r.U i = r.U b
  · have d := mt (s.toward o.outer o.2.2).mpr t0
    have e := Ne.trans_eq (r.different o.outer).symm l
    rw [hues,if_neg d,if_neg e,hues,if_neg (l.trans_ne s.xy.symm),if_pos l]
    exact triMiss (by decide : (0 : Fin 6) ≠ 5) (by decide) (hn5 _) _
  have diff := (s.sw.diff (r.link n m o.outer)).symm
  have hh : hues (r.U x) (r.U b) h (r.U i) (mix 0 2) = H (h (r.U i)) := by
    rw [hues]; split
    · rfl
    rfl
  rw [hh]
  exact hueMiss _ _ _ _ _ diff _

theorem centers (d : r.Inside i j) (l : r.Center i) (m : r.Center j) :
    s.board.dye i j = H (h (r.U i)) := by
  rw [s.board.inside d,s.board.center d.1 l,s.board.center d.rev.1 m]
  change hues (r.U x) (r.U b) h (r.U i) (mix (twist (r.C i = r.C b) 1) (twist (r.C j = r.C b) 1)) = _
  by_cases e : r.U i = r.U b
  · rw [hues,if_neg (e.trans_ne s.xy.symm),if_pos e]
    have eq : r.C j = r.C b ↔ r.C i ≠ r.C b := by
      constructor
      · exact fun n k => d.1 (d.2.symm.trans (n.trans k.symm))
      intro k
      have w := (r.inU e.symm).resolve_left (Ne.symm k)
      exact d.2.trans w.symm
    by_cases n : r.C i = r.C b
    · rw [tw1 _ n,tw0 _ (fun u => eq.mp u n)]; rfl
    rw [tw0 _ n,tw1 _ (eq.mpr n)]; rfl
  have a1 : r.C i ≠ r.C b := fun n => e (r.sameU n)
  have a2 : r.C j ≠ r.C b := fun n => e (d.eq.trans (r.sameU n))
  rw [tw0 _ a1,tw0 _ a2,hues]
  split
  · rfl
  rfl

theorem exit (l : g p i) : s.board.dye i p =
    if u i = 1 then (if r.U i = r.U x then 5 else 0) else H (h (r.U i)) := by
  have n := s.ends.reg (Quartic.sep r.v.s l).symm
  have k : p ∈ r.C i := Classical.byContradiction fun e => s.ends.noWeak ⟨l,e⟩
  have o := r.pOuter k
  have f : r.U i ≠ r.U b := by
    rcases s.ends.all l with m|m
    · exact (r.sameU m).trans_ne s.xy
    exact (r.sameU m).trans_ne s.far.symm
  rw [s.board.outer n o]
  change hues (r.U x) (r.U b) h (r.U i) (mix (twist (r.C i = r.C b) (u i)) 2) = _
  rw [tw0 _ (fun e => f (r.sameU e)),hues]
  rcases s.lab.small n o with k|k <;> rw [k] <;> split_ifs <;> first | rfl | contradiction

theorem atVertex (d : g p i) (l : g p j) (e : s.board.dye i p = s.board.dye j p) : i = j := by
  rw [s.exit d,s.exit l] at e
  have eq : u i = u j ∧ r.U i = r.U j := by
    have ai : p ∈ r.C i := Classical.byContradiction fun m => s.ends.noWeak ⟨d,m⟩
    have aj : p ∈ r.C j := Classical.byContradiction fun m => s.ends.noWeak ⟨l,m⟩
    have hi' := s.lab.small (s.ends.reg (r.np ai)) (r.pOuter ai)
    have hj' := s.lab.small (s.ends.reg (r.np aj)) (r.pOuter aj)
    have ok : h (r.U i) = h (r.U j) → r.U i = r.U j := by
      rcases s.ends.all d with m|m <;> rcases s.ends.all l with n|n <;>
        rw [r.sameU m,r.sameU n] <;> first | exact fun _ => rfl | exact fun f => (s.sep f).elim | exact fun f => (s.sep f.symm).elim
    by_cases a : u i = 1 <;> by_cases b : u j = 1
    · rw [if_pos a,if_pos b] at e
      have o : (r.U i = r.U x ↔ r.U j = r.U x) := by
        split_ifs at e <;> tauto
      refine ⟨a.trans b.symm,?_⟩
      rcases s.ends.all d with m|m <;> rcases s.ends.all l with n|n <;>
        rw [r.sameU m,r.sameU n] at o ⊢ <;> first | rfl | simp [s.diff.symm] at o
    · rw [if_pos a,if_neg b] at e
      split at e <;> first | exact (hn5 _ e.symm).elim | exact (hn0 _ e.symm).elim
    · rw [if_neg a,if_pos b] at e
      split at e <;> first | exact (hn5 _ e).elim | exact (hn0 _ e).elim
    rw [if_neg a,if_neg b] at e
    exact ⟨(hi'.resolve_right a).trans (hj'.resolve_right b).symm,ok (hinj e)⟩
  have same : r.C i = r.C j := by
    have w := eq.2
    rcases s.ends.all d with m|m <;> rcases s.ends.all l with n|n <;>
      rw [r.sameU m,r.sameU n] at w <;> rw [m,n] <;>
      first | rfl | exact (s.diff w).elim | exact (s.diff w.symm).elim
  exact Classical.byContradiction fun m => s.lab.row (s.ends.reg (Quartic.sep r.v.s d).symm) same m eq.1

end Path
end Quartic.Six.Rows

