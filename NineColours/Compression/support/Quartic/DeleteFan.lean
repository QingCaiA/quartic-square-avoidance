import Quartic.Full
namespace Quartic.Fan
variable {V : Type} {g : V → V → Prop} {x i j k l p r a b u v z t y w : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

theorem common (h : Full g x) (s : Route g x c P)
    (m : Twins g x (mark P) i j p k l r)
    (e : Box g x i p z t) (f : Box g x j p z v) :
    Clear (mark P) c i t (c p z) ∨ Clear (mark P) c j v (c p z) := by
  by_contra! bad
  obtain ⟨d,b,dl,o,v1⟩ := block h s m e bad.1
  obtain ⟨a,u,al,w',v2⟩ := block h s m.rev f bad.2
  have eq := s.proper.inj (back h.simple (s.box o).ab) (back h.simple (s.box w').ab)
    ((s.proper.sym (back h.simple (s.box o).ab)).trans
      (v1.trans (v2.symm.trans (s.proper.sym (s.box w').ab))))
  subst a
  have gd : g x d := dl.elim (fun e' => e'.symm ▸ m.snd.1.left) (fun e' => e'.symm ▸ m.snd.1.right)
  have tv : v = t := ((h.single gd (s.box o) (s.box w')).2.resolve_right
    (fun t' => (s.box o).bv t'.1)).2
  subst v
  exact e.bv (h.corner m.fst.1.left m.fst.1.right m.fst.1.ne e.ab.1 f.ab.1 e.ab.2.2
    (h.simple.2 _ _ e.va.1) (h.simple.2 _ _ f.va.1) e.va.2.1)

theorem two [Fintype V] (h : Full g x) (hq : 25 ≤ q) (s : Route g x c P)
    (m : Twins g x (mark P) i j p k l r) : Free g q := by
  obtain ⟨z,t,a'⟩ := m.fst.2.1
  obtain ⟨w,v,b'⟩ := m.fst.2.2
  by_cases eq : z = w
  · subst w
    rcases common h s m (s.box a') (s.box b') with o|o
    · exact move h.toSparse h.deg hq s m (s.box a') (fun _ => o)
    exact move h.toSparse h.deg hq s m.rev (s.box b') (fun _ => o)
  rcases distinct h s m.fst a' b' eq with o|o
  · exact move h.toSparse h.deg hq s m (s.box a') (fun t' => (o t').elim)
  exact move h.toSparse h.deg hq s m.rev (s.box b') (fun t' => (o t').elim)

theorem install [Fintype V] (h : Full g x) (hq : 25 ≤ q) (s : Route g x c P) :
    Free g q := by
  by_cases y' : ∃ i j p, Double g x (mark P) i j p
  · obtain ⟨i,j,p,m⟩ := y'
    by_cases no : ∀ k l r, Double g x (mark P) k l r → k = i ∨ l = i
    · exact one h.toHub h.deg hq s.kept.guard m (h.light s m.1.left) no
    push_neg at no
    obtain ⟨k,l,r,n,ki,li⟩ := no
    have miss {a b} (d : Double g x (mark P) a b r) (bi : b ≠ i) : j ≠ a := by
      intro eq
      subst a
      exact bi (m.rev.unique h.toHub (h.light s m.1.right) d.1 d.2.1).1
    exact two h hq s (show Twins g x (mark P) i j p k l r from
      ⟨m,n,ki.symm,li.symm,miss n li,miss n.rev ki⟩)
  push_neg at y'
  exact zero h.toHub h.deg hq s.kept.guard y'

/-- Graph-level, including reselection and all remote coincidences.
The vertex is kept isolated, so both sides have the same vertex type. -/
theorem delete [Fintype V] (h : Full g x) (hq : 25 ≤ q) :
    Free g q ↔ Free (dropAt g x) q := by
  refine ⟨fun a => restrict a x,?_⟩
  rintro ⟨c,z,t⟩
  obtain ⟨_,s⟩ := select h.simple z t
  exact install h hq s

/-- This local reduction can be composed without tracking the previous palette. -/
inductive Steps {V : Type} : (V → V → Prop) → (V → V → Prop) → Prop
  | done (g) : Steps g g
  | step {g h x} : Full g x → Steps (dropAt g x) h → Steps g h

theorem chain [Fintype V] {r : V → V → Prop} (s : Steps g r) (hq : 25 ≤ q) :
    Free g q ↔ Free r q := by
  induction s with
  | done => rfl
  | step h _ ih => exact (delete h hq).trans ih

end Quartic.Fan
