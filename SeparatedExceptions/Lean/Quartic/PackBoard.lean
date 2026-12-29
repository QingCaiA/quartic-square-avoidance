import Quartic.PackJoint

-- Based on SixTable and SixSafe. Only the immediate neighbours of a marked
-- block need to avoid the fourth high colour.
namespace Quartic.Pack
open Finset B1 B1.Blocks Six Six.Table
variable {V A : Type} [DecidableEq V] {g : V → V → Prop} {r : Blocks g}
  {k : V → Fin 3} {t : V → V → Fin 3} {w : A → V}
  {h : UnitId V → Fin 4} {m : UnitId V → Prop} {f : A → Fin 6}
  {q : UnitId V → UnitId V → Fin 4} {x y z a b : V}

structure Board (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (h : UnitId V → Fin 4) (m : UnitId V → Prop) (q : UnitId V → UnitId V → Fin 4) : Prop where
  lab : r.Labels k t
  fit : Fit r.Adj h
  spec : Special r.Adj h m
  symq : ∀ X Y, q X Y = q Y X
  neq : ∀ X Y, h X ≠ q X Y
  res : ∀ X Y, q X Y ≠ 3

namespace Board
variable (s : Board r k t h m q)
include s

theorem midSym (x y : V) : mid r h q x y = mid r h q y x := by
  classical
  by_cases p : ∃ U, Via r x y U
  · obtain ⟨_,e⟩ := p; rw [midVia h q e,midVia h q e.rev]
  have n : ¬∃ U, Via r y x U := fun ⟨u,e⟩ => p ⟨u,e.rev⟩
  rw [mid,mid,dif_neg p,dif_neg n,s.symq]

theorem sym (x y : V) : col r k t h m q x y = col r k t h m q y x := by
  classical
  by_cases i : y ∈ r.C x
  · by_cases j : x ∈ r.C y
    · rw [onCol k t h m q i,onCol k t h m q j]
      by_cases e : r.C y = r.D x
      · rw [s.lab.own e,s.lab.own (r.opposite e).2.2.symm,r.oppU e]
        unfold Six.paint symb
        rw [Nat.add_comm]
      have a : r.Outer x y := ⟨i,e⟩
      have b : r.Outer y x := ⟨j,fun l => e (r.opposite l).2.2.symm⟩
      rw [s.lab.pin (r.receives b),s.lab.pin (r.receives a),s.lab.over a,s.lab.over b]
      rfl
    simp only [col,if_pos i,if_neg j]
  by_cases j : x ∈ r.C y
  · simp only [col,if_neg i,if_pos j]
  simp only [col,if_neg i,if_neg j,s.midSym x y]

theorem spare (e : y ∉ r.C x) : ∃ l, h (r.U x) ≠ l ∧ Six.Table.alt m (r.U x) ≠ hi l ∧
    col r k t h m q x y = hi l := by
  classical
  have adj {a b} (i : r.Outer x a) (w : r.U a = r.U b) : h (r.U x) ≠ h (r.U b) :=
    w ▸ s.fit (r.local_edge i)
  by_cases j : x ∈ r.C y
  · have o := r.asymm j e
    refine ⟨_,(s.fit (r.local_edge o)).symm,altDiff (fun n => (s.spec _ n).2 _ (r.simple.2 _ _ (r.local_edge o))),?_⟩
    rw [s.sym,onCol k t h m q j,s.lab.tip o e,s.lab.over o]
    rfl
  rw [gap k t h m q (show r.Blank x y from ⟨e,j⟩)]
  by_cases b : ∃ U, Via r x y U
  · obtain ⟨U,l⟩ := b
    rw [midVia h q l]
    obtain ⟨a,_,i,_,rfl,_⟩ := l
    exact ⟨_,adj i rfl,altDiff (fun n => (s.spec _ n).2 _ (r.local_edge i)),rfl⟩
  rw [mid,dif_neg b]
  exact ⟨_,s.neq _ _,altDiff (fun _ => s.res _ _),rfl⟩

theorem proper : Proper g (col r k t h m q) := by
  refine ⟨fun {_ _} _ => s.sym _ _,?_⟩
  have dis {x y z} (i : y ∈ r.C x) (e : z ∉ r.C x)
      (l : col r k t h m q x y = col r k t h m q x z) : False := by
    obtain ⟨_,a,b,t0⟩ := s.spare e
    rw [onCol k t h m q i,t0] at l
    exact paintAway _ _ _ a b _ _ l
  intro x y z a b e
  by_cases i : y ∈ r.C x
  · by_cases j : z ∈ r.C x
    · rw [onCol k t h m q i,onCol k t h m q j] at e
      have n : Six.Table.alt m (r.U x) ≠ 0 := by unfold Six.Table.alt; split <;> decide
      exact s.lab.col i j (paintInj _ _ n (altDiff (fun l => (s.spec _ l).1)) _ _ _ e)
    exact (dis i j e).elim
  by_cases j : z ∈ r.C x
  · exact (dis j i e.symm).elim
  exact r.spare a i b j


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


variable (ct : Contacts r w) (ps : Ready (fun i => r.U (w i)) (Arrow r w) h m f)
include ct ps
theorem around {i j : A} (o : r.Outer (w i) z) (e : r.C (w j) = r.D z) :
    f j = col r k t h m q (w i) z ∨ f i = col r k t h m q (w j) z := by
  have pi := s.tip o (ct.noCenter i)
  have cz := r.receives o
  rcases ps.hit (show Arrow r w i j from ⟨z,o,e⟩) with l|b
  · left; rw [onCol _ _ _ _ _ o.1,s.lab.over o,pi,l]; rfl
  have haveOut : ∃ y, r.Outer (w j) y := by
    by_contra n
    -- z belongs to the triple of w j and is a center.
    exact r.full n (r.opposite e).1 cz
  obtain ⟨y,d⟩ := haveOut
  right
  rw [onCol _ _ _ _ _ (r.opposite e).1,s.lab.own (r.opposite e).2.2.symm,
    s.tip d (ct.noCenter j),s.lab.pin cz,b]
  rfl

theorem contact {i j : A} (d : i ≠ j) (l : g (w i) z) (n : g (w j) z) :
    f j = col r k t h m q (w i) z ∨ f i = col r k t h m q (w j) z := by
  rcases ct.shape d l n with ⟨o,e⟩|⟨o,e⟩
  · exact s.around ct ps o e
  exact (s.around ct ps o e).symm

omit s in
theorem clear {i : A} (e : g (w i) z) : col r k t h m q (w i) z ≠ f i := by
  rw [onCol _ _ _ _ _ (ct.free e)]
  unfold Six.paint
  split_ifs
  · exact (ps.nz i).symm
  · exact (ps.third i).symm
  exact (ps.avoid i).symm


end Board
end Quartic.Pack
