import Quartic.Long
namespace Quartic
open Finset Growth

variable {V C : Type} [DecidableEq V] [Fintype V] {g r : V → V → Prop}
  {F : Edge V → C} {e f : Edge V} {n q D : ℕ}

theorem track_size (s : Simple g) (k : DistinctAt g F) (d : Narrow g D)
    (u : Live g e) (stop : Strip g (n+1) → False) :
    (cell (Reach (Hop g F)) e).card ≤ cap D n := by
  apply le_trans _ (ball_bound (R := Hop g F) (x := e) (fun {_ _} t => t.flip)
    (track_degree s k d))
  apply card_le_card
  intro f m
  apply stopped _ (cell_mem.mp m)
  intro z h
  obtain ⟨L,_⟩ := shell_line s k u h
  exact stop L

/-- Compress any successful colouring by separating the connected components
of equal opposite edges before greedily reusing labels. -/
theorem without_strip (s : Simple g) (deg : AtMost g 4) (av : Avoidable g)
    (d : Narrow g D) (stop : Strip g (n+1) → False) (l : cap D n * 6 < q) :
    Free g q := by
  classical
  let r : V → V → Prop := fun _ _ => False
  have pos : 0 < q := by omega
  have empty : Free r q :=
    ⟨fun _ _ => ⟨0,pos⟩,⟨fun h => False.elim h,fun h => False.elim h⟩,
      fun {_ _ _ _} h => False.elim h⟩
  obtain ⟨C,c,p,t⟩ := av
  rcases isEmpty_or_nonempty V with v|hv
  · obtain ⟨f,_⟩ := empty
    exact ⟨f,⟨fun {x _} => isEmptyElim x,fun {x _ _} => isEmptyElim x⟩,
      fun {x _ _ _} => isEmptyElim x⟩
  obtain ⟨x⟩ := hv
  letI : Nonempty C := ⟨c x x⟩
  obtain ⟨F,onE,k⟩ := encode s p
  suffices z : Peel g r (Reach (Hop g F)) q from (peel_iff s z pos).mpr empty
  refine ⟨⟨fun _ h => h,fun _ _ h => h⟩,fun {_ _} h => False.elim h,
    Growth.equiv (fun {_ _} a => a.flip),?_,?_,?_⟩
  · intro e f u ne
    have a := other_live u ne
    exact ⟨a,fun ⟨_,_,h,_⟩ => h,Classical.byContradiction
      (fun m => k _ _ a (live_end a u) ne m (same_ink u))⟩
  · intro e h _
    apply lt_of_le_of_lt _ l
    exact matching_bound s deg (track_size s k d h stop)
      (fun _ m => live_end h (cell_mem.mp m))
  intro x y z w b
  right
  rcases t b.a b.b b.c b.d b.e b.f with h|h
  · exact .inl (Reach.step ⟨by rw [onE _ _ b.a,onE _ _ b.c,h],_,_,_,_,b,rfl,rfl⟩)
  exact .inr (Reach.step ⟨by rw [onE _ _ b.b,onE _ _ b.d,h],_,_,_,_,b.rot,rfl,rfl⟩)

omit [DecidableEq V] [Fintype V] in
theorem Narrow.mono (b : Below r g) (d : Narrow g D) : Narrow r D := by
  intro x y e
  rcases d (b e) with u|u
  · exact .inl (fun S p => u S (fun _ m => b (p _ m)))
  exact .inr (fun S p => u S (fun _ m => b (p _ m)))

omit [DecidableEq V] [Fintype V] in
theorem general_width (deg : AtMost g 4) : Narrow g 3 :=
  fun {x _} _ => .inl (deg x)

theorem critical_long (u : Critical g q) (d : Narrow g D)
    (l : cap D n * 6 < q) : Nonempty (Strip g (n+1)) := by
  by_contra h
  exact u.2.2.2.1 (without_strip u.1 u.2.1 u.2.2.1 d (fun L => h ⟨L⟩) l)

/-- Independent vertices of degree four, arbitrary square loads. -/
theorem separated_palette_four (s : Simple g) (deg : AtMost g 4) (av : Avoidable g)
    (a : SeparatedFour g) : Free g 295 := by
  by_contra no
  obtain ⟨r,b,u⟩ := extract s deg av no
  have d : Narrow r 2 := a.mono b
  obtain ⟨L⟩ := critical_long (n := 24) u d (by decide +kernel)
  exact critical_strip u (by decide) L (by decide) (fun _ _ _ _ _ e => a.mono b e)

end Quartic
