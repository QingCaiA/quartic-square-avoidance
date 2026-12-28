import Quartic.SixFork
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z a b i j : V}
  {r : Six.Rows g p} {X Y Z : UnitId V}

def Faces (r : Six.Rows g p) (X : UnitId V) (a : V) :=
  r.Fork a ∧ ∃ x, r.Reg x ∧ r.Outer x a ∧ r.U x = X

def Mixed (r : Six.Rows g p) (X : UnitId V) :=
  ∃ a b, r.Faces X a ∧ r.Faces X b ∧ r.C a ≠ r.C b

theorem Faces.pin (i : r.Faces X a) : ∃ x, r.Reg x ∧ r.Pin x a ∧ r.U x = X := by
  obtain ⟨n,x,d,o,m⟩ := i
  obtain ⟨y,e,k⟩ := r.outerPin o n.1
  exact ⟨_,r.regSame d e.symm,k,(r.sameU e).trans m⟩

theorem Faces.uniq (i : r.Faces X a) (j : r.Faces Y a) : X = Y := by
  obtain ⟨_,_,m,s⟩ := i.pin
  obtain ⟨_,_,n,t⟩ := j.pin
  exact s.symm.trans ((congrArg r.U (r.pinUnique m.flip n.flip)).trans t)

theorem Faces.back (i : r.Faces X a) (e : r.Pin a b) :
    r.Reg b ∧ r.U b = X := by
  obtain ⟨_,n,w,t⟩ := i.pin
  rw [r.pinUnique e w.flip]
  exact ⟨n,t⟩

theorem Faces.into (m : r.Fork a) (i : r.Reg b) (o : r.Dart a b) :
    r.Faces (r.U b) (r.mateOf a) := ⟨m.other,b,i,(m.dart o).flip.1,rfl⟩

theorem ViaF.faces (l : r.Gap x y) (o : r.ViaF x a b y) :
    r.Faces (r.U x) a ∧ r.Faces (r.U y) (r.mateOf a) :=
  ⟨⟨o.fork,x,l.reg,o.i.outer,rfl⟩,o.t.eq.symm ▸ Faces.into o.fork o.t.rev.1 o.j⟩

theorem ViaF.far (l : r.Gap x y) (o : r.ViaF x a b y) : r.U x ≠ r.U y := by
  intro e
  rcases r.inU e with d|d
  · have z := r.outer_change o.i.outer d
    have dy : r.Dart y a := ⟨z.1,fun w => l.rev.free (show r.Pin y a from ⟨z,w⟩).center,o.fork.1⟩
    exact sep r.v.s l.2.2.1 (o.i.other dy)
  have k := d.trans o.t.2.symm
  have t := r.regSend o.t.rev.1 (r.outer_change o.i.outer k) o.j.center
  exact o.j.2.1 t.1.1

theorem ViaF.reverseMixed (l : r.Gap x y) (o : r.ViaF x a b y) (d : r.ViaF y i j x) :
    r.Mixed (r.U y) :=
  ⟨_,_,(d.faces l.rev).1,(o.faces l).2,fun m =>
    o.i.next l o.j o.t d.i (m.trans o.fork.mate.2.symm)⟩

theorem between (u : r.Reg x) (o : r.Outer x a) (v : r.Outer y b)
    (m : r.U x = r.U y) (d : a ≠ b) : r.Inside x y :=
  ⟨u,(r.inU m.symm).resolve_left (fun e => d (r.outer_unique u o (r.outer_change v e)))⟩

theorem twoSides (u : r.Reg x) (o : r.Outer x a) (v : r.Outer y b) (w : r.Outer z i)
    (m : r.U x = r.U y) (l : r.U x = r.U z) (d : a ≠ b) : i = a ∨ i = b := by
  have t := between u o v m d
  rcases r.inU l.symm with e|e
  · exact .inl (r.outer_unique u (r.outer_change w e) o)
  exact .inr (r.outer_unique t.rev.1 (r.outer_change w (e.trans t.2.symm)) v)

theorem Mixed.two (m : r.Mixed X) :
    ∃ a b, r.Faces X a ∧ r.Faces X b ∧ r.C a ≠ r.C b ∧
      ∀ ⦃c⦄, r.Faces X c → c = a ∨ c = b := by
  obtain ⟨a,b,d,e,f⟩ := m
  refine ⟨a,b,d,e,f,?_⟩
  obtain ⟨x,u,o,l⟩ := d.2
  obtain ⟨y,_,v,k⟩ := e.2
  rintro i ⟨_,z,_,w,t⟩
  exact twoSides u o v w (l.trans k.symm) (l.trans t.symm) (ne_of_apply_ne r.C f)

theorem Mixed.closed (m : r.Mixed X) (n : r.Adj X Y) : False := by
  obtain ⟨a,b,d,e,f⟩ := m
  obtain ⟨x,u,o,l⟩ := d.2
  obtain ⟨y,_,v,k⟩ := e.2
  obtain ⟨z,i,_,j,w,t,_⟩ := n
  rcases twoSides u o v w (l.trans k.symm) (l.trans t.symm) (ne_of_apply_ne r.C f) with m|m
  · exact d.1.2 (m ▸ j)
  exact e.1.2 (m ▸ j)

theorem Faces.degree (l : r.Faces X a) (e : r.Adj X Y) (f : r.Adj X Z) : Y = Z := by
  obtain ⟨x,n,m,k⟩ := l.2
  obtain ⟨y,b,_,s,v,t,w⟩ := e
  obtain ⟨z,c,_,u,i,d,o⟩ := f
  rcases twoSides n m v i (k.trans t.symm) (k.trans d.symm)
    (fun e => l.1.2 (e.symm ▸ s)) with q|q
  · exact (l.1.2 (q ▸ u)).elim
  exact w.symm.trans ((congrArg r.U q.symm).trans o)

theorem Faces.away (l : r.Faces (r.U x) a) (d : r.Weak x) :
    r.Outer x a := by
  obtain ⟨y,_,o,k⟩ := l.2
  rcases r.inU k with e|e
  · exact r.outer_change o e
  obtain ⟨z,i,f⟩ := r.turn o l.1.1
  have u : r.Inside x z := ⟨d.reg,f.trans e⟩
  have m := r.notAcross (r.forkDrop l.1) i.1 (r.regLive u.rev.1) d.1 (r.edge u.rev.mem)
  exact (d.2 (m ▸ r.forkDrop l.1)).elim

theorem Faces.sameWeak (l : r.Faces (r.U x) a) (d : r.Weak x) (e : r.Weak y)
    (t : r.U x = r.U y) : x = y := by
  have q : r.Faces (r.U y) a := t ▸ l
  have w := l.away d
  have o : r.Dart x a := ⟨w.1,fun k => d.free ⟨_,w,k⟩,l.1.1⟩
  have k := q.away e
  exact o.other ⟨k.1,fun m => e.free ⟨_,k,m⟩,l.1.1⟩

theorem Faces.notSource (l : r.Faces (r.U x) a) (d : r.Weak x) (o : r.Dart x y)
    (e : r.Reg y) : False :=
  l.1.2 (r.outer_unique d.reg o.outer (l.away d) ▸ e)

end Quartic.Six.Rows

