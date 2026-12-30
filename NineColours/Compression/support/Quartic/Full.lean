import Quartic.Pivot
namespace Quartic.Fan
variable {V : Type} {g : V → V → Prop} {x i j k l p r a b u v z t y w : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

def Unique (g : V → V → Prop) := ∀ ⦃a b i j k⦄, a ≠ b →
  g a i → g b i → g a j → g b j → g a k → g b k → i ≠ j → i ≠ k → j = k

structure Full (g : V → V → Prop) (x : V) : Prop extends Sparse g x where
  deg : AtMost g 4
  uniq : Unique g
  ray : ∀ ⦃i p⦄, g x i → dropAt g x i p → ∃ k, g x k ∧ i ≠ k ∧ g k p

theorem cross (h : Full g x) (s : Route g x c P) (m : Double g x (mark P) i j p)
    (a' : P i p z t) (b' : P j p w v) (ne : z ≠ w) (d' : P p z a b) : b = w := by
  have e := s.box a'
  have f := s.box b'
  have o := s.box d'
  have gi := m.1.left
  have gj := m.1.right
  have iz : i ≠ z := e.au
  have iw : i ≠ w := fun eq => h.out gj f (eq ▸ gi)
  have jz : j ≠ z := fun eq => h.out gi e (eq ▸ gj)
  rcases exhaust h.deg (h.simple.2 _ _ e.ab.1) (h.simple.2 _ _ f.ab.1) e.bu.1 f.bu.1
    m.1.ne iz iw jz f.au ne (h.simple.2 _ _ o.va.1) with eq|eq|eq|eq
  · subst b
    obtain ⟨_,⟨_,rfl⟩|⟨eq,_⟩⟩ := h.single gi e o.rot.rot.rot
    · exact (s.split a' d').elim
    exact (e.bv eq).elim
  · subst b
    exact (ne (h.single gj f o.rot.rot.rot).1).elim
  · exact (o.bv eq.symm).elim
  exact eq

theorem distinct (h : Full g x) (s : Route g x c P) (m : Double g x (mark P) i j p)
    (a' : P i p z t) (b' : P j p w v) (ne : z ≠ w) :
    ¬mark P p z ∨ ¬mark P p w := by
  by_contra! bad
  obtain ⟨⟨a,b,u'⟩,⟨u,y',v'⟩⟩ := bad
  have := cross h s m a' b' ne u'
  subst b
  have := cross h s m.rev b' a' ne.symm v'
  subst y'
  have e := s.box u'
  have f := s.box v'
  have := h.uniq ne (h.simple.2 _ _ e.ab.1) (h.simple.2 _ _ f.ab.1)
    e.bu.1 (h.simple.2 _ _ e.uv.1) (h.simple.2 _ _ f.uv.1) f.bu.1 e.au f.au
  subst u
  exact s.split u' (s.rev (s.half v'))

/-- A block at the alternative leg must be supported by the mark of one
of the two remaining spokes. Both the value and the supporting square matter. -/
theorem block (h : Full g x) (s : Route g x c P)
    (m : Twins g x (mark P) i j p k l r) (e : Box g x i p z t)
    (bad : ¬Clear (mark P) c i t (c p z)) :
    ∃ d b, (d = k ∨ d = l) ∧ P d r b t ∧ c d r = c p z := by
  have gi := m.fst.1.left
  have ip := m.fst.2.1
  have it := back h.simple e.va
  obtain ⟨d,gd,id',dt⟩ := h.ray gi it
  have dj : d ≠ j := by
    intro eq
    subst d
    exact e.bv (h.corner gi m.fst.1.right m.fst.1.ne e.ab.1 m.fst.1.second e.ab.2.2
      it.1 dt it.2.2)
  have dl : d = k ∨ d = l := ((m.list h.deg gd).resolve_left id'.symm).resolve_left dj
  have dr : mark P d r := dl.elim (fun eq => eq.symm ▸ m.snd.2.1) (fun eq => eq.symm ▸ m.snd.2.2)
  have tr := m.off h.toHub it.1 it.2.2
  unfold Clear at bad
  push_neg at bad
  obtain ⟨a,b,mk,y',cb⟩ := bad
  have neq (l' : c t b = c p z) : b ≠ z := by
    intro q'
    subst b
    exact e.bv (s.proper.inj (back h.simple e.bu) e.uv
      ((s.proper.sym (back h.simple e.bu)).trans (l'.symm.trans (s.proper.sym (back h.simple e.uv)))))
  rcases y' with eq|eq
  · subst a
    have := h.light s gi mk ip
    subst b
    exact (e.au (s.proper.inj (back h.simple e.ab) e.bu
      ((s.proper.sym (back h.simple e.ab)).trans cb))).elim
  subst a
  have bi : b ≠ i := fun y => e.bv (h.light s gi ip (s.kept.sym (y ▸ mk)))
  have bd : b ≠ d := fun y => tr (h.light s gd (s.kept.sym (y ▸ mk)) dr)
  obtain ⟨u,v,o⟩ := mk
  have f := s.box o
  have bz := neq cb
  have dz : d ≠ z := fun eq => h.out gi e (eq ▸ gd)
  rcases exhaust h.deg e.va.1 (h.simple.2 _ _ dt) (h.simple.2 _ _ e.uv.1) f.ab.1
    id' e.au bi.symm dz bd.symm bz.symm (h.simple.2 _ _ f.va.1) with eq|eq|eq|eq
  · subst v
    exact (bz (h.single gi e f.rot.rot.rot).1).elim
  · subst v
    have du := s.rev (s.half o)
    have := h.light s gd (show mark P d u from ⟨_,_,du⟩) dr
    subst u
    exact ⟨d,b,dl,du,(s.color du).trans ((s.proper.sym (back h.simple f.ab)).trans cb)⟩
  · subst v
    have uz : u = p := s.proper.inj (back h.simple f.uv) (back h.simple e.bu)
      ((s.proper.sym (back h.simple f.uv)).trans ((s.color o).symm.trans (cb.trans (s.proper.sym e.bu))))
    subst u
    exact (bi (h.uniq e.bv e.bu.1 (h.simple.2 _ _ e.uv.1)
      (h.simple.2 _ _ f.bu.1) f.ab.1 (h.simple.2 _ _ e.ab.1) e.va.1 bz.symm e.au.symm)).elim
  exact (f.bv eq.symm).elim

end Quartic.Fan
