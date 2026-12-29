import Quartic.SixLists
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z a b : V}
  {r : Six.Rows g p} {X Y : UnitId V}

theorem hiLow (d : Fin 4) : hi d ≠ 0 ∧ hi d ≠ 1 := (by decide : ∀ t, hi t ≠ 0 ∧ hi t ≠ 1) d

def Single (r : Six.Rows g p) := ∀ ⦃X Y⦄, r.Mixed X → r.Mixed Y → X = Y

theorem plainFree [Fintype V] (no : ∀ ⦃x⦄, p ∈ r.C x → r.Fork x)
    (e : r.Fork a) (one : r.Single) : Free g 6 := by
  classical
  obtain ⟨f,inj⟩ := r.marks
  obtain ⟨h,adj,ban,miss,other⟩ := r.slot f inj e
  have pick (X) : ∃ t : Fin 4, r.Mixed X → ∀ i, r.Faces X i → t ≠ f i := by
    by_cases m : r.Mixed X
    · obtain ⟨a,b,_,_,_,all⟩ := m.two
      obtain ⟨t,u,v⟩ := (by decide : ∀ a b : Fin 4, ∃ t, t ≠ a ∧ t ≠ b) (f a) (f b)
      refine ⟨t,fun _ i w => ?_⟩
      rcases all w with rfl|rfl <;> assumption
    exact ⟨0,fun w => (m w).elim⟩
  choose t w using pick
  let H (U) : Fin 6 := if r.Mixed U then 1 else hi (h U)
  let W (U) : Fin 6 := if r.Mixed U then hi (t U) else 1
  let F (x) := hi (f x)
  have sp : r.Spine False F := ⟨no,fun {_ _} i j m => inj i j (hiInj m),
    fun {_} _ => hiLow _,fun {_ _} _ _ _ => id⟩
  obtain ⟨k,l,u⟩ := r.labels
  suffices r.Plain F H W from this.free u
  refine ⟨sp,?_,?_,?_,one,?_,?_,?_,?_⟩
  · intro X
    unfold H W
    split
    · exact ⟨by decide,(hiLow _).1,(hiLow _).2⟩
    exact ⟨(hiLow _).1,by decide,(hiLow _).2.symm⟩
  · intro X Y i
    have m : ¬r.Mixed X := fun w => w.closed i
    have n : ¬r.Mixed Y := fun w => w.closed (r.simple.2 _ _ i)
    simp only [H,W,if_neg m,if_neg n]
    exact ⟨fun d => adj i (hiInj d),trivial⟩
  · intro X a i
    unfold H W F
    split
    · rename_i d
      exact ⟨(hiLow _).2.symm,fun k => w X d a i (hiInj k),(hiLow _).2.symm⟩
    rename_i d
    exact ⟨fun k => ban X ⟨d,_,i,.inl (hiInj k)⟩,(hiLow _).2.symm,
      fun k => ban X ⟨d,_,i,.inr (hiInj k)⟩⟩
  · intro X m; exact if_pos m
  · intro X n; exact if_neg n
  · intro x i
    simp only [H,W,F,if_neg (show ¬r.Mixed (r.U x) from i.noMix)]
    exact ⟨(hiLow _).1,fun l => miss i (hiInj l.symm),(hiLow _).2⟩
  intro x y a i j d o
  have n := (r.different d.outer).trans_eq o.eq.symm
  simp only [H,F,if_neg (show ¬r.Mixed (r.U x) from i.noMix),other i j n]

end Quartic.Six.Rows

