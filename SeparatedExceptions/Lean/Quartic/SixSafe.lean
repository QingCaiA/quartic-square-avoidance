import Quartic.SixTable
namespace Quartic.Six.Table
open Finset B1 B1.Blocks
variable {V A : Type} [DecidableEq V] {g : V → V → Prop} {r : Blocks g}
  {k : V → Fin 3} {t : V → V → Fin 3} {w : A → V}
  {h : UnitId V → Fin 4} {m : UnitId V → Prop} {f : A → Fin 4}
  {q : UnitId V → UnitId V → Fin 4} {x y z a b : V}
  (s : Table r k t w h m f q)
include s

theorem tip (o : r.Outer x z) (n : ¬r.Center x) : k x = 0 :=
  s.lab.tip o (fun i => n ⟨z,o,i⟩)

theorem pairZero (e : r.C a = r.D x) (nx : ¬r.Center x) (na : ¬r.Center a)
    (o : r.Outer x z) : col r k t h m q x a = 0 := by
  obtain ⟨d,p,l⟩ := r.turn o
  have c := r.receives p
  have w : ∃ b, r.Outer a b := by
    by_contra no
    exact r.full no (show d ∈ r.C a from (r.opposite (e.trans (r.sameD l.symm))).1) c
  obtain ⟨b,j⟩ := w
  rw [onCol k t h m q (r.opposite e).2.1,s.lab.own e,s.tip o nx,s.tip j na]
  rfl

theorem double (l : r.Bare x a b y) (n : r.Blank y x) (d : r.Blank a b)
    (i : a ∈ r.C x) (j : b ∈ r.C y) {U} (e : Via r x y U) :
    col r k t h m q x a = col r k t h m q b y := by
  have nx := r.empty_end (r.v.s.2 _ _ l.d) (show r.Blank x y from ⟨n.2,n.1⟩)
  have ny := r.empty_end l.d n
  have na := r.empty_end l.b d
  have nb := r.empty_end (r.v.s.2 _ _ l.b) (show r.Blank b a from ⟨d.2,d.1⟩)
  have ea : r.C a = r.D x := Classical.byContradiction
    fun u => na (r.receives (show r.Outer x a from ⟨i,u⟩))
  have eb : r.C b = r.D y := Classical.byContradiction
    fun u => nb (r.receives (show r.Outer y b from ⟨j,u⟩))
  obtain ⟨_,_,o,p,_⟩ := e
  rw [s.pairZero ea nx na o,s.sym b y,s.pairZero eb ny nb p]

theorem via (l : r.Bare x a b y) (n : r.Blank y x) :
    col r k t h m q x a = col r k t h m q b y ∨
    col r k t h m q a b = col r k t h m q y x := by
  classical
  have i : a ∈ r.C x := Classical.byContradiction fun o =>
    l.f (r.spare l.a o (r.v.s.2 _ _ l.d) n.2)
  have j : b ∈ r.C y := Classical.byContradiction fun o =>
    l.e (r.spare l.d n.1 (r.v.s.2 _ _ l.c) o)
  by_cases d : r.Blank a b
  · by_cases u : ∃ U, Via r x y U
    · obtain ⟨_,e⟩ := u; exact .inl (s.double l n d i j e)
    by_cases v : ∃ U, Via r b a U
    · obtain ⟨_,e⟩ := v
      have jb : y ∈ r.C b := Classical.byContradiction fun o =>
        l.f (r.spare l.c o (r.v.s.2 _ _ l.b) d.2).symm
      have ia : x ∈ r.C a := Classical.byContradiction fun o =>
        l.e (r.spare (r.v.s.2 _ _ l.a) o l.b d.1)
      exact .inl (s.double l.rot.rot d n jb ia e).symm
    have k : ¬∃ U, Via r a b U := fun ⟨_,e⟩ => v ⟨_,e.rev⟩
    have aa := joinedEnds l.b d i
    have bb := joinedEnds (r.v.s.2 _ _ l.b) (show r.Blank b a from ⟨d.2,d.1⟩) j
    right
    rw [gap _ _ _ _ _ d,gap _ _ _ _ _ n,s.midSym y x,mid,mid,dif_neg k,dif_neg u,aa,bb]
  have u : b ∈ r.C a := Classical.byContradiction fun o =>
    d ⟨o,fun p => o (l.rev.twice j p).2.2.2⟩
  obtain ⟨o,ca,w',bb⟩ := l.twice i u
  obtain ⟨p,cb,_⟩ := l.rev.twice j bb
  have vm : Via r y x (r.U a) := ⟨b,a,p,o,(r.oppU w').symm,rfl⟩
  right
  rw [gap _ _ _ _ _ n,midVia h q vm,onCol _ _ _ _ _ u,s.lab.own w',
    s.lab.pin ca,s.lab.pin cb]
  rfl

theorem diag (l : Quad g x a b y) (e : r.C x = r.C b) :
    col r k t h m q x a = col r k t h m q b y ∨
    col r k t h m q a b = col r k t h m q y x := by
  have i := r.exactCol l.e e l.a (r.v.s.2 _ _ l.b)
  have j := r.exactCol l.e e (r.v.s.2 _ _ l.d) l.c
  have nx := s.lab.row e l.e
  have na : t x a ≠ t x y := fun o => l.f (s.lab.col i j o)
  rw [s.sym a b,s.sym y x,onCol _ _ _ _ _ i,onCol _ _ _ _ _ j,
    onCol _ _ _ _ _ (e ▸ i : a ∈ r.C b),onCol _ _ _ _ _ (e ▸ j : y ∈ r.C b),
    ← s.lab.sync e,← r.sameU e]
  exact (paintCover _ _ nx na).imp_right Eq.symm

theorem safe : Safe g (col r k t h m q) := by
  intro x a b y i j u v d e
  have l : Quad g x a b y := ⟨i,j,u,v,d,e⟩
  by_cases eq : r.C x = r.C b
  · exact s.diag l eq
  by_cases fe : r.C a = r.C y
  · exact (s.diag l.rot fe).symm.imp_left Eq.symm
  have bare : r.Bare x a b y := ⟨l,eq,fe⟩
  rcases bare.needGap with l|l|l|l
  · exact (s.via bare.rot l).symm.imp_left Eq.symm
  · exact (s.via bare.rot.rot l).imp Eq.symm Eq.symm
  · exact (s.via bare.rot.rot.rot l).symm.imp_right Eq.symm
  exact s.via bare l

theorem around {i j : A} (o : r.Outer (w i) z) (e : r.C (w j) = r.D z) :
    hi (f j) = col r k t h m q (w i) z ∨ hi (f i) = col r k t h m q (w j) z := by
  have pi := s.tip o (s.ct.noCenter i)
  have cz := r.receives o
  rcases s.ps.hit (show Arrow r w i j from ⟨z,o,e⟩) with l|⟨p,b⟩
  · left; rw [onCol _ _ _ _ _ o.1,s.lab.over o,pi,l]; rfl
  have haveOut : ∃ y, r.Outer (w j) y := by
    by_contra n
    -- z belongs to the triple of w j and is a center.
    exact r.full n (r.opposite e).1 cz
  obtain ⟨y,d⟩ := haveOut
  right
  rw [onCol _ _ _ _ _ (r.opposite e).1,s.lab.own (r.opposite e).2.2.symm,
    s.tip d (s.ct.noCenter j),s.lab.pin cz,b]
  change hi 3 = alt m (r.U (w j))
  simp only [alt,if_pos p]

theorem contact {i j : A} (d : i ≠ j) (l : g (w i) z) (n : g (w j) z) :
    hi (f j) = col r k t h m q (w i) z ∨ hi (f i) = col r k t h m q (w j) z := by
  rcases s.ct.shape d l n with ⟨o,e⟩|⟨o,e⟩
  · exact s.around o e
  exact (s.around o e).symm

theorem clear {i : A} (e : g (w i) z) : col r k t h m q (w i) z ≠ hi (f i) := by
  rw [onCol _ _ _ _ _ (s.ct.free e)]
  exact paintAway _ _ _ (s.ps.avoid i).symm (altDiff (s.ps.mark i)) _ _

end Quartic.Six.Table

