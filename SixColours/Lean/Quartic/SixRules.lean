import Quartic.SixBare

namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}

def Inside (r : Six.Rows g p) (x y : V) := r.Reg x ∧ r.C y = r.D x
def Gap (r : Six.Rows g p) (x y : V) := x ≠ p ∧ y ≠ p ∧ g x y ∧ r.Blank x y

theorem Inside.rev (i : r.Inside x y) : r.Inside y x :=
  ⟨r.regOf (r.opp i.1 i.2).1 (r.opp i.1 i.2).2.2.symm,(r.opp i.1 i.2).2.2.symm⟩

theorem Inside.mem (i : r.Inside x y) : y ∈ r.C x := (r.opp i.1 i.2).2.1

theorem Inside.eq [DecidableEq V] (i : r.Inside x y) : r.U x = r.U y := r.oppU i.1 i.2

theorem Gap.rev (i : r.Gap x y) : r.Gap y x :=
  ⟨i.2.1,i.1,r.v.s.2 _ _ i.2.2.1,i.2.2.2.2,i.2.2.2.1⟩

theorem Gap.reg (i : r.Gap x y) : r.Reg x := r.emptyReg i.2.2.1 i.1 i.2.2.2

theorem Gap.free (i : r.Gap x y) : ¬r.Center x := r.emptyEnd i.2.2.1 i.2.2.2

theorem Gap.inn (i : r.Gap x y) (t : x ∈ r.C a) : r.Inside x a := by
  have h : r.C x = r.D a := Classical.byContradiction
    fun n => i.free (r.receives (show r.Outer a x from ⟨t,n⟩) i.1)
  exact ⟨i.reg,(r.opposite t h).2.symm⟩

theorem weakOrder (wx : r.Weak x) (wy : r.Weak y) (d : x ≠ y)
    (h : g x z) (k : g y z) (n : z ≠ p) :
    (r.Dart x z ∧ r.Inside y z) ∨ (r.Dart y z ∧ r.Inside x z) := by
  have i := wx.col h n
  have j := wy.col k n
  have test {x : V} (w : r.Weak x) (e : x ∈ r.C z) : r.Inside x z := by
    have l : r.C x = r.D z := Classical.byContradiction fun o => w.free
      (r.receives (show r.Outer z x from ⟨e,o⟩) w.live)
    exact ⟨w.reg,(r.opposite e l).2.symm⟩
  by_cases t : x ∈ r.C z
  · have l := test wx t
    refine .inr ⟨⟨j,fun m => d (wx.apart wy (l.rev.2.trans (test wy m).rev.2.symm)),n⟩,l⟩
  have v : y ∈ r.C z := by
    by_contra o
    exact d (r.spare n (r.v.s.2 _ _ h) t (r.v.s.2 _ _ k) o)
  exact .inl ⟨⟨i,t,n⟩,test wy v⟩

abbrev Tint (V : Type) := V → V → Fin 6

structure Rules (r : Six.Rows g p) (c e : Tint V) (f : V → Fin 6) : Prop where
  join : ∀ ⦃x y⦄, y ∈ r.C x → x ∈ r.C y → c x y = c y x
  inj : ∀ ⦃x y z⦄, y ∈ r.C x → z ∈ r.C x → c x y = c x z → y = z
  diag : ∀ ⦃x y a b⦄, x ≠ y → r.C x = r.C y → a ∈ r.C x → b ∈ r.C x → a ≠ b →
    c x a = c y b ∨ c x b = c y a
  away : ∀ ⦃x y z⦄, y ∈ r.C x → r.Dart z x → c x y ≠ c z x
  esym : ∀ ⦃x y⦄, r.Gap x y → e x y = e y x
  miss : ∀ ⦃x y z⦄, y ∈ r.C x → r.Gap x z → c x y ≠ e x z
  twins : ∀ ⦃x a b y⦄, r.Gap x y → r.Gap a b → r.Inside x a → r.Inside y b →
    c x a = c y b ∨ e x y = e a b
  middle : ∀ ⦃x a b y⦄, r.Gap x y → r.Dart x a → r.Dart y b → r.Inside a b →
    c x a = c y b ∨ e x y = c a b
  bend : ∀ ⦃x a b y⦄, r.Gap x y → r.Dart x a → r.Dart a b → r.Inside y b →
    c x a = c y b ∨ e x y = c a b
  onp : ∀ ⦃x⦄, p ∈ r.C x → c x p = f x
  pinj : ∀ ⦃x y⦄, g p x → g p y → f x = f y → x = y
  pmiss : ∀ ⦃x y⦄, r.Weak x → y ∈ r.C x → c x y ≠ f x
  close : ∀ ⦃x y a⦄, r.Weak x → r.Weak y → r.Dart x a → r.Inside y a →
    c x a = f y ∨ c y a = f x

namespace Rules
variable {c e : Tint V} {f : V → Fin 6} (s : r.Rules c e f)

noncomputable def ink (r : Six.Rows g p) (c e : Tint V) (f : V → Fin 6) (x y : V) : Fin 6 := by
  classical
  exact if x = p then f y else if y = p then f x else if y ∈ r.C x then c x y
    else if x ∈ r.C y then c y x else e x y

theorem px (r : Six.Rows g p) (c e : Tint V) (f : V → Fin 6) (x : V) :
    ink r c e f p x = f x := by simp [ink]
theorem xp (r : Six.Rows g p) (c e : Tint V) (f : V → Fin 6) (x : V) :
    ink r c e f x p = f x := by by_cases i : x = p <;> simp [ink,i]
theorem gap (c e f) (n : r.Gap x y) : ink r c e f x y = e x y := by
  simp [ink,n.1,n.2.1,n.2.2.2.1,n.2.2.2.2]

include s
theorem col (i : y ∈ r.C x) : ink r c e f x y = c x y := by
  by_cases n : y = p
  · subst y; rw [xp,s.onp i]
  simp [ink,r.np i,n,i]

theorem sym (i : g x y) : ink r c e f x y = ink r c e f y x := by
  by_cases n : x = p
  · subst x; rw [px,xp]
  by_cases m : y = p
  · subst y; rw [px,xp]
  by_cases a : y ∈ r.C x
  · by_cases b : x ∈ r.C y
    · rw [s.col a,s.col b,s.join a b]
    simp [ink,a,b,n,m]
  by_cases b : x ∈ r.C y
  · simp [ink,a,b,n,m]
  have l : r.Gap x y := ⟨n,m,i,a,b⟩
  rw [gap _ _ _ l,gap _ _ _ l.rev,s.esym l]

theorem proper : Proper g (ink r c e f) := by
  have dis {x y z} (i : y ∈ r.C x) (j : g x z) (o : z ∉ r.C x) :
      ink r c e f x y ≠ ink r c e f x z := by
    rw [s.col i]
    by_cases a : z = p
    · subst z; rw [xp]; exact s.pmiss ⟨r.v.s.2 _ _ j,o⟩ i
    by_cases b : x ∈ r.C z
    · rw [s.sym j,s.col b]; exact s.away i ⟨b,o,r.np i⟩
    have l : r.Gap x z := ⟨r.np i,a,j,o,b⟩
    rw [gap _ _ _ l]; exact s.miss i l
  refine ⟨fun {_ _} => s.sym,?_⟩
  intro x y z i j k
  by_cases n : x = p
  · subst x; rw [px,px] at k; exact s.pinj i j k
  by_cases l : y ∈ r.C x
  · by_cases o : z ∈ r.C x
    · rw [s.col l,s.col o] at k; exact s.inj l o k
    exact (dis l j o k).elim
  by_cases o : z ∈ r.C x
  · exact (dis o i l k.symm).elim
  exact r.spare n i l j o

theorem diagonal (l : Quad g x a b y) (d : r.C x = r.C b) :
    ink r c e f x a = ink r c e f b y ∨ ink r c e f a b = ink r c e f y x := by
  have n := r.notPairP l.e d
  have i := r.exactCol n l.e d l.a (r.v.s.2 _ _ l.b)
  have j := r.exactCol n l.e d (r.v.s.2 _ _ l.d) l.c
  rw [s.sym l.b,s.sym l.d,s.col i,s.col j,s.col (d ▸ i : a ∈ r.C b),s.col (d ▸ j : y ∈ r.C b)]
  exact (s.diag l.e d i j l.f).imp_right Eq.symm

theorem through [Fintype V] (l : r.Bare p x z y) :
    ink r c e f p x = ink r c e f z y ∨ ink r c e f x z = ink r c e f y p := by
  obtain ⟨a,b⟩ := l.bothWeak
  rw [px,xp,s.sym l.c,s.col (a.col l.b l.e.symm),s.col (b.col (r.v.s.2 _ _ l.c) l.e.symm)]
  rcases weakOrder a b l.f l.b (r.v.s.2 _ _ l.c) l.e.symm with ⟨d,i⟩|⟨d,i⟩
  · exact (s.close a b d i).symm.imp_left Eq.symm
  exact (s.close b a d i).imp_left Eq.symm

theorem bendCase (l : r.Bare x a b y) (u : r.Gap x y) (na : a ≠ p) (nb : b ≠ p)
    (i : b ∈ r.C a) (j : a ∉ r.C b) :
    ink r c e f x a = ink r c e f b y ∨ ink r c e f a b = ink r c e f y x := by
  have ox : r.Dart x a := ⟨l.one u.1 u.2.2.2.1,l.rot.lone i,na⟩
  have oy := u.rev.inn (l.rot.rot.one nb j)
  rw [s.col ox.1,s.col oy.rev.mem,s.join oy.rev.mem oy.mem,s.col i,gap _ _ _ u.rev,← s.esym u]
  exact (s.bend u ox ⟨i,j,nb⟩ oy).imp_right Eq.symm

theorem gaps (l : r.Bare x a b y) (u : r.Gap x y) (na : a ≠ p) (nb : b ≠ p) :
    ink r c e f x a = ink r c e f b y ∨ ink r c e f a b = ink r c e f y x := by
  by_cases i : b ∈ r.C a
  · by_cases j : a ∈ r.C b
    · have ix : r.Dart x a := ⟨l.one u.1 u.2.2.2.1,l.rot.lone i,na⟩
      have iy : r.Dart y b := ⟨l.rev.one u.2.1 u.2.2.2.2,l.rev.rot.lone j,nb⟩
      have t : r.Inside a b := by
        have m : r.C b = r.D a := by
          by_contra q
          have h : r.Pin a b := ⟨⟨i,q⟩,j⟩
          obtain ⟨z,d,e⟩ := r.mate nb
          have k := r.pinMate h d e
          exact l.left ((congrArg r.C (r.spare na (r.v.s.2 _ _ l.a) ix.2.1 k.1 k.2.1)).trans e.symm)
        exact ⟨r.regOf i m,m⟩
      rw [s.col ix.1,s.sym l.c,s.col iy.1,s.col i,gap _ _ _ u.rev,← s.esym u]
      exact (s.middle u ix iy t).imp_right Eq.symm
    exact s.bendCase l u na nb i j
  by_cases j : a ∈ r.C b
  · have w := s.bendCase l.rev u.rev nb na j i
    rw [s.sym l.rev.a,s.sym l.rev.c,s.sym l.rev.b,s.sym l.rev.d] at w
    exact w.imp_left Eq.symm
  have d : r.Gap a b := ⟨na,nb,l.b,i,j⟩
  have t := d.inn (l.one u.1 u.2.2.2.1)
  have o := d.rev.inn (l.rev.one u.2.1 u.2.2.2.2)
  rw [s.col t.rev.mem,s.sym l.c,s.col o.rev.mem,gap _ _ _ d,gap _ _ _ u.rev,← s.esym u]
  exact (s.twins u d t.rev o.rev).imp_right Eq.symm

theorem safe [Fintype V] : Safe g (ink r c e f) := by
  intro x a b y i j k u n m
  have l : Quad g x a b y := ⟨i,j,k,u,n,m⟩
  by_cases t : r.C x = r.C b
  · exact s.diagonal l t
  by_cases o : r.C a = r.C y
  · exact (s.diagonal l.rot o).symm.imp_left Eq.symm
  have v : r.Bare x a b y := ⟨l,t,o⟩
  by_cases nx : x = p
  · subst x; exact s.through v
  by_cases na : a = p
  · subst a; exact (s.through v.rot).symm.imp_left Eq.symm
  by_cases nb : b = p
  · subst b; exact (s.through v.rot.rot).imp Eq.symm Eq.symm
  by_cases ny : y = p
  · subst y; exact (s.through v.rot.rot.rot).symm.imp_right Eq.symm
  rcases v.someBlank nx na nb ny with d|d|d|d
  · exact (s.gaps v.rot ⟨na,nx,r.v.s.2 _ _ i,d.2,d.1⟩ nb ny).symm.imp_left Eq.symm
  · exact (s.gaps v.rot.rot ⟨nb,na,r.v.s.2 _ _ j,d.2,d.1⟩ ny nx).imp Eq.symm Eq.symm
  · exact (s.gaps v.rot.rot.rot ⟨ny,nb,r.v.s.2 _ _ k,d.2,d.1⟩ nx na).symm.imp_right Eq.symm
  exact s.gaps v ⟨nx,ny,r.v.s.2 _ _ u,d.2,d.1⟩ na nb

theorem finish [Fintype V] : Free g 6 := ⟨_,s.proper,s.safe⟩

end Rules
end Quartic.Six.Rows

