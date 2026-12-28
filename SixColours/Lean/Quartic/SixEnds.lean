import Quartic.SixRules
namespace Quartic.Six.Rows
open Finset B1 Neon Triple
variable {V C : Type} {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}
  {c : V → V → C}

theorem transport (s : Simple g) (h : Proper g c) (t : Safe g c)
    {u v w : V} (uv : u ≠ v) (xa : x ≠ a) (xp : x ≠ w) (ap : a ≠ w)
    (uw : u ≠ p) (vw : v ≠ p)
    (i : Common g x a u) (j : Common g x a v) (k : Common g x a p) (l : Common g u v w) :
    c u w = c p x ∨ c u w = c p a := by
  have m : Common g u v x := ⟨s.2 _ _ i.1,s.2 _ _ j.1⟩
  have n : Common g u v a := ⟨s.2 _ _ i.2,s.2 _ _ j.2⟩
  rw [← h.sym k.1,← h.sym k.2]
  have d := t i.1 n.1 j.2 m.2 xa uv
  rw [h.sym n.1,h.sym m.2] at d
  rcases d with e|e
  · have d1 := forced s h t xa i j k uw vw e
    have d2 := forced s h t uv m n l xp ap ((h.sym m.1).trans (e.trans (h.sym j.2)))
    exact .inr (d2.1.trans ((h.sym m.2).trans d1.2.1.symm))
  have d1 := forced s h t xa j i k vw uw e.symm
  have d2 := forced s h t uv n m l ap xp ((h.sym n.1).trans (e.trans (h.sym j.1)))
  exact .inl (d2.1.trans ((h.sym n.2).trans d1.1.symm))

theorem carried (h : Proper g c) (t : Safe g c) (ex : r.End x)
    (i : r.Inside x a) (o : r.Outer a b) :
    ∃ y, g p y ∧ r.C y = r.C x ∧ c a b = c p y := by
  obtain ⟨y,d,e⟩ := r.mate (r.regLive i.1)
  obtain ⟨u,n,m⟩ := r.mate (r.regLive i.rev.1)
  have j : r.Inside x u := ⟨i.1,m.symm.trans i.2⟩
  have xp : x ≠ b := fun l => o.2 ((congrArg r.C l.symm).trans i.rev.2)
  have yp : y ≠ b := fun l => o.2 ((congrArg r.C l.symm).trans (e.symm.trans i.rev.2))
  have px := r.edge ex.2
  have py := r.edge (e ▸ ex.2 : p ∈ r.C y)
  rcases transport r.v.s h t n d xp yp (r.regLive i.rev.1) (r.regLive j.rev.1)
    (show Common g x y a from ⟨r.edge i.mem,r.edge (e ▸ i.mem : a ∈ r.C y)⟩)
    ⟨r.edge j.mem,r.edge (e ▸ j.mem : u ∈ r.C y)⟩ ⟨px,py⟩
    ⟨r.edge o.1,r.edge (m ▸ o.1 : b ∈ r.C u)⟩ with k|k
  · exact ⟨_,r.v.s.2 _ _ px,rfl,k⟩
  exact ⟨_,r.v.s.2 _ _ py,e.symm,k⟩

structure Ends (r : Six.Rows g p) (x z : V) : Prop where
  first : r.End x
  last : r.End z
  diff : r.C x ≠ r.C z

namespace Ends
variable (e : r.Ends x z)
include e

theorem all {y} (l : g p y) : r.C y = r.C x ∨ r.C y = r.C z :=
  fullAt e.first.2 e.last.2 e.diff l

theorem reg {y} (n : y ≠ p) : r.Reg y := by
  by_contra f
  rcases e.all (r.v.s.2 _ _ (r.edge (r.forkDrop ⟨n,f⟩))) with t|t
  · exact f (r.regSame e.first.1 t.symm)
  exact f (r.regSame e.last.1 t.symm)

theorem noWeak {y} (n : r.Weak y) : False :=
  noThird e.first.2 e.last.2 e.diff n

variable [DecidableEq V]
theorem apart (av : Avoidable g) : r.U x ≠ r.U z := by
  obtain ⟨_,c,h,t⟩ := av
  intro l
  have i : r.Inside x z := ⟨e.first.1,(r.inU l.symm).resolve_left e.diff.symm⟩
  obtain ⟨a,a1,a2,j⟩ := carried h t e.first i (r.pOuter e.last.2)
  have eq := h.inj (r.v.s.2 _ _ (r.edge e.last.2)) a1 ((h.sym (r.edge e.last.2)).symm.trans j)
  exact e.diff (a2.symm.trans (congrArg r.C eq.symm))

theorem separate (av : Avoidable g) : ¬r.Adj (r.U x) (r.U z) := by
  obtain ⟨_,c,h,t⟩ := av
  rintro ⟨a,b,na,nb,o,ea,eb⟩
  obtain ⟨u,w,m⟩ := r.outerPin o (r.regLive nb)
  have hu : r.Inside x u := by
    have k : r.C u ≠ r.C x := fun j => r.terminal (r.regSame e.first.1 j.symm)
      (j.symm ▸ e.first.2) m.center
    exact ⟨e.first.1,(r.inU ((r.sameU w).trans ea)).resolve_left k⟩
  have hb : r.Inside z b := by
    have k : r.C b ≠ r.C z := fun j => r.terminal nb (j.symm ▸ e.last.2) m.flip.center
    exact ⟨e.last.1,(r.inU eb).resolve_left k⟩
  obtain ⟨d,i,j,l⟩ := carried h t e.first hu m.1
  obtain ⟨d',i',j',l'⟩ := carried h t e.last hb m.flip.1
  have eq := h.inj i i' (l.symm.trans ((h.sym (r.edge m.1.1)).trans l'))
  exact e.diff (j.symm.trans ((congrArg r.C eq).trans j'))

end Ends
variable [DecidableEq V]

theorem endSide (i : r.End x) (o : r.Outer a b) (n : b ≠ p) (j : r.U a = r.U x) :
    r.Inside x a := by
  have q : r.C a ≠ r.C x := fun l => n
    (r.outer_unique (r.regSame i.1 l.symm) o (r.outer_change (r.pOuter i.2) l.symm))
  exact ⟨i.1,(r.inU j).resolve_left q⟩

theorem endNbr (i : r.End x) {X Y} (l : r.Adj (r.U x) X) (m : r.Adj (r.U x) Y) :
    X = Y := by
  obtain ⟨a,b,na,nb,o,u,v⟩ := l
  obtain ⟨d,f,_,nf,q,u',v'⟩ := m
  have da := (endSide i q (r.regLive nf) u').2.trans (endSide i o (r.regLive nb) u).2.symm
  exact v.symm.trans ((congrArg r.U (r.outer_unique na o (r.outer_change q da))).trans v')

theorem endSwatch [Fintype V] (i : r.End x) (d : r.U x ≠ r.U z) :
    ∃ h q, Swatch r.Adj h q ∧ h (r.U x) ≠ h (r.U z) := by
  apply splitSwatch r.simple r.degree d
  rintro ⟨_,_,n,l,m,_⟩; exact n (endNbr i l m)

end Quartic.Six.Rows

