import Quartic.PoleTable

namespace Quartic.B1.Blocks
open Finset Triple
variable {V : Type} {g : V → V → Prop}
  {x y z a b c : V} {r : Blocks g}

theorem richEq (r : Blocks g) (e : Rich g x y) : r.C x = r.C y := by
  obtain ⟨A,w,h⟩ := e.set
  have u : A = r.C x := eq_of_subset_of_card_le (fun _ i => r.fill e (h _ i))
    ((r.size x).trans w.symm).le
  exact u.symm.trans (eq_of_subset_of_card_le (fun _ i => r.fill e.flip (h _ i).rev)
    ((r.size y).trans w.symm).le)

structure Bare (r : Blocks g) (x u w y : V) extends Quad g x u w y where
  left : r.C x ≠ r.C w
  right : r.C u ≠ r.C y

namespace Bare

theorem rot (l : r.Bare x a b y) : r.Bare a b y x :=
  ⟨l.toQuad.rot,l.right,l.left.symm⟩

theorem rev (l : r.Bare x a b y) : r.Bare y b a x :=
  ⟨(l.toQuad.rev r.v.s).rot.rot,l.right.symm,l.left.symm⟩

theorem lone (l : r.Bare x a b y) (h : a ∈ r.C x) (k : y ∈ r.C x) : False := by
  obtain ⟨t,n,e⟩ := r.mate x
  have i : t ≠ b := fun m => l.left (m ▸ e)
  exact l.right (r.richEq ⟨l.f,x,t,b,⟨r.v.s.2 _ _ l.a,l.d⟩,
    ⟨r.v.s.2 _ _ (r.edge (e ▸ h : a ∈ r.C t)),
      r.v.s.2 _ _ (r.edge (e ▸ k : y ∈ r.C t))⟩,⟨l.b,r.v.s.2 _ _ l.c⟩,n,l.e,i⟩)

theorem twice (l : r.Bare x a b y) (h : a ∈ r.C x) (m : b ∈ r.C a) :
    r.Outer x a ∧ r.Center a ∧ r.C b = r.D a ∧ a ∈ r.C b := by
  have i := r.asymm h (fun n => l.rot.lone m n)
  have k : r.C b = r.D a := by
    by_contra f
    obtain ⟨t,j,e⟩ := r.turn i
    exact l.left (e.symm.trans (congrArg r.C (r.outer_unique j ⟨m,f⟩)))
  exact ⟨i,r.receives i,k,(r.opposite k).1⟩

theorem needGap (l : r.Bare x a b y) :
    r.Blank x a ∨ r.Blank a b ∨ r.Blank b y ∨ r.Blank y x := by
  have dir {u v} (o : ¬ r.Blank u v) : v ∈ r.C u ∨ u ∈ r.C v := by
    by_cases k : v ∈ r.C u
    · exact .inl k
    exact .inr (Classical.byContradiction fun i => o ⟨k,i⟩)
  by_contra fail
  have h := dir (show ¬r.Blank x a from fun w => fail (.inl w))
  have k := dir (show ¬r.Blank a b from fun w => fail (.inr (.inl w)))
  have m := dir (show ¬r.Blank b y from fun w => fail (.inr (.inr (.inl w))))
  have i := dir (show ¬r.Blank y x from fun w => fail (.inr (.inr (.inr w))))
  rcases h with h|h
  · have u := i.resolve_right (l.lone h)
    have t := m.resolve_right (l.rot.rot.rot.lone u)
    have v := k.resolve_right (l.rot.rot.lone t)
    exact l.rot.rot.lone t (l.twice h v).2.2.2
  have u := k.resolve_left (fun f => l.rot.lone f h)
  have t := m.resolve_left (fun f => l.rot.rot.lone f u)
  exact l.rot.lone (l.rev.twice t u).2.2.2 h

end Bare

variable [DecidableEq V] {k : V → Fin 3} {t : V → V → Fin 3}
  {p : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}

theorem far_pair (l : r.Bare x a b y) (gap : r.Blank y x)
    (i : r.Outer x a) (j : r.Outer y b) : r.U x ≠ r.U y := by
  intro eq
  rcases r.inU eq with w|w
  · exact sep r.v.s l.b (r.outer_unique (r.outer_change i w) j)
  exact gap.1 (r.opposite w).2.1

theorem joinedEnds (e : g a b) (n : r.Blank a b)
    (d : a ∈ r.C x) : r.U x = r.U a := by
  by_cases i : r.C a = r.D x
  · exact r.oppU i
  exact (r.empty_end e n (r.receives (show r.Outer x a from ⟨d,i⟩))).elim

namespace Scheme
variable (s : Scheme r k t p q)
include s

theorem viaGap (l : r.Bare x a b y) (m : r.Blank y x) :
    ink r k t p q a b = ink r k t p q y x := by
  have h : a ∈ r.C x := Classical.byContradiction fun n =>
    l.f (r.spare l.a n (r.v.s.2 _ _ l.d) m.2)
  have k' : b ∈ r.C y := Classical.byContradiction fun n =>
    l.e (r.spare l.d m.1 (r.v.s.2 _ _ l.c) n)
  by_cases d : r.Blank a b
  · have ea := joinedEnds l.b d h
    have eb := joinedEnds (r.v.s.2 _ _ l.b) ⟨d.2,d.1⟩ k'
    rw [blank d,blank m,ea,eb,s.sw.sym (r.U a) (r.U b)]
  have u : b ∈ r.C a := Classical.byContradiction fun n =>
    d ⟨n,fun w => n (l.rev.twice k' w).2.2.2⟩
  obtain ⟨i,ca,w,o⟩ := l.twice h u
  obtain ⟨j,cb,_⟩ := l.rev.twice k' o
  have f := s.sw.via (far_pair l m i j).symm
    (show r.Adj (r.U y) (r.U a) by rw [r.oppU w]; exact r.local_edge j) (r.local_edge i)
  rw [blank m,common q u,s.lab.own w,s.lab.pin ca,s.lab.pin cb,f]
  rfl

theorem diagonal (l : Quad g x a b y) (e : r.C x = r.C b) :
    ink r k t p q x a = ink r k t p q b y ∨ ink r k t p q a b = ink r k t p q y x := by
  have i := r.exactCol l.e e l.a (r.v.s.2 _ _ l.b)
  have j := r.exactCol l.e e (r.v.s.2 _ _ l.d) l.c
  have n := s.lab.row e l.e
  have m : t x a ≠ t x y := fun f => l.f (s.lab.col i j f)
  rw [s.sym a b,s.sym y x,common q i,common q j,common q (e ▸ i : a ∈ r.C b),
    common q (e ▸ j : y ∈ r.C b),← s.lab.sync e,← r.sameU e]
  exact (dye_cover _ n m).imp_right Eq.symm

theorem safe : Safe g (ink r k t p q) := by
  intro x a b y u v w z n m
  have l : Quad g x a b y := ⟨u,v,w,z,n,m⟩
  by_cases e : r.C x = r.C b
  · exact s.diagonal l e
  by_cases f : r.C a = r.C y
  · exact (s.diagonal l.rot f).symm.imp_left Eq.symm
  have t0 : r.Bare x a b y := ⟨l,e,f⟩
  rcases t0.needGap with h|h|h|h
  · exact .inl (s.viaGap t0.rot h).symm
  · exact .inr (s.viaGap t0.rot.rot h).symm
  · exact .inl (s.viaGap t0.rot.rot.rot h)
  exact .inr (s.viaGap t0 h)

end Scheme
end Quartic.B1.Blocks

namespace Quartic.B1

theorem local_five {V : Type} [Fintype V] {g : V → V → Prop} (s : Simple g) (d : AtMost g 4)
    (test : Aligned g) (h : AllPoles g) : Free g 5 := by
  classical
  obtain ⟨r⟩ := blocks ⟨s,d,test⟩ h
  obtain ⟨k,t,i⟩ := r.label_exists
  obtain ⟨p,q,c⟩ := r.palette
  have w : r.Scheme k t p q := ⟨i,c⟩
  exact ⟨_,w.proper,w.safe⟩

theorem five {V : Type} [Fintype V] {g : V → V → Prop} (s : Simple g) (d : AtMost g 4)
    (av : Avoidable g) (h : AllPoles g) : Free g 5 :=
  local_five s d (aligns ⟨s,d,av⟩) h

theorem classify {V : Type} [Fintype V] {g : V → V → Prop} (s : Simple g) (d : AtMost g 4)
    (h : AllPoles g) : (Avoidable g ↔ Aligned g) ∧ (Free g 5 ↔ Aligned g) :=
  ⟨⟨fun a => aligns ⟨s,d,a⟩,fun t => (local_five s d t h).possible⟩,
    ⟨fun a => aligns ⟨s,d,a.possible⟩,fun t => local_five s d t h⟩⟩

end Quartic.B1
