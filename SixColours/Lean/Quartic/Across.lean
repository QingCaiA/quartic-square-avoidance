import Quartic.Window
namespace Quartic
open Finset
namespace Strip
variable {V : Type} {g : V → V → Prop} {n : ℕ} (L : Strip g n)
  {i j k : ℤ} {b c d : Bool} {x y : V}

variable {L} {z u : V}

theorem Window.trace (w : L.Window i) (l : i-1 ≤ j) (r : j ≤ i+2)
    (e : L.Extra j b x) (p : Quad g (L.v j b) x y z) :
    ∃ k c m d, z = L.v k c ∧ y = L.v m d ∧ Near j b k c ∧ Near k c m d ∧
      L.Extra m d x ∧ j ≠ m := by
  have t : Site n j := w.site (by omega) (by omega)
  rcases L.neigh (w.s.2 _ _ p.d) with f|⟨k,c,h,rfl⟩
  · exact (p.f (L.unique w.s w.a w.h t e f).2).elim
  have u : Site n k := w.site (by unfold Near at h; omega) (by unfold Near at h; omega)
  rcases L.neigh (w.s.2 _ _ p.c) with f|⟨m,d,hm,rfl⟩
  · exact (L.high w.s u f ((w.a j t.1 t.2 _ _ (w.s.2 _ _ p.d)).resolve_left
      (L.high w.s t e))).elim
  refine ⟨_,_,_,_,rfl,rfl,h,hm,?_⟩
  unfold Near at h hm
  rcases L.neigh (w.s.2 _ _ p.b) with f|⟨t',b',h',v⟩
  · refine ⟨f,?_⟩
    rintro rfl
    exact p.e (congrArg (L.v _) (L.unique w.s w.a w.h t e f).1)
  unfold Near at h'
  exact (L.outside w.s w.a t (show Site n t' from ⟨by have := w.lo; omega, by have := w.hi; omega⟩) e v).elim

theorem Window.extraOpp (w : L.Window i) (m : Ends i j k) (e : L.Extra j b x)
    (t : L.Tag k x) (p : Quad g (L.v j b) x y z) : L.Taken i y z := by
  have h := m
  unfold Ends at h
  obtain ⟨l,c,r,d,rfl,rfl,v,u,f,ne⟩ := w.trace (by omega) (by omega) e p
  unfold Near at v u
  have eq := (w.cut.2 m ⟨b,e⟩ t (by omega) (by omega) (show L.Tag r x from ⟨d,f⟩)).resolve_left ne.symm
  subst r
  have dc : d = c := u.resolve_left (fun z => by omega) |>.2
  subst d
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show l = i by omega]
    exact .inr (.inl ⟨_,rfl,rfl⟩)
  rw [show l = k+1 by omega]
  exact .inl (.inl ⟨_,rfl,rfl⟩)

theorem Window.railOpp (w : L.Window i) (p : Quad g (L.v i b) (L.v (i+1) b) y z) :
    L.Taken i y z := by
  rcases L.neigh (w.s.2 _ _ p.d) with e|⟨j,c,h,rfl⟩
  · obtain ⟨k,c,m,d,kc,rfl,_,u,f,ne⟩ := w.trace (by omega) (by omega) e (p.rev w.s).rot
    obtain ⟨rfl,rfl⟩ := w.eqcol (by omega) (by omega) (by unfold Near at *; omega)
      (by unfold Near at *; omega) kc
    have mn : m ≠ i+1 := by
      rintro rfl
      exact w.cut.1 ⟨z,⟨_,e⟩,⟨_,f⟩⟩
    unfold Near at u
    exact .inl (.inr ⟨_,_,_,.inr ⟨by omega,rfl⟩,rfl,f,⟨_,e⟩⟩)
  rcases L.neigh p.b with f|⟨k,d,u,rfl⟩
  · obtain ⟨k,d,m,a',kc,v,ht,hu,e,ne⟩ := w.trace (by omega) (by omega) f p.rot
    unfold Near at ht hu h
    have eq := (w.eqcol (by omega) (by omega) (by omega) (by omega) kc).1
    have mn : m ≠ i := by
      rintro rfl
      exact w.cut.1 ⟨y,⟨_,e⟩,⟨_,f⟩⟩
    exact .inr (.inr ⟨_,_,_,.inl ⟨by omega,rfl⟩,v,e,⟨_,f⟩⟩)
  have r := L.straight w.s w.a (w.site (by unfold Near at u; omega) (by unfold Near at u; omega))
    (w.site (by unfold Near at h; omega) (by unfold Near at h; omega)) p.c
  have nj : ¬(j = i+1 ∧ c = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.f rfl
  have nk : ¬(k = i ∧ d = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.e rfl
  have q : j = i ∧ k = i+1 ∧ c = d := by
    cases c <;> cases b <;> cases d <;> simp [Near] at h u r nj nk ⊢ <;> omega
  obtain ⟨rfl,rfl,rfl⟩ := q
  exact .inr (.inl ⟨_,rfl,rfl⟩)

theorem Window.itemOpp (w : L.Window i) (e : L.Item i x y) (p : Quad g x y z u) :
    L.Taken i z u := by
  rcases e with ⟨b,rfl,rfl⟩|⟨_,_,_,m,rfl,f,t⟩
  · exact w.railOpp p
  exact w.extraOpp m f t p

theorem Window.opposite (w : L.Window i) (e : L.Taken i x y) (p : Quad g x y z u) :
    L.Taken i z u :=
  e.elim (fun h => w.itemOpp h p) (fun h => (w.itemOpp h (p.rev w.s)).flip)

end Strip
end Quartic
