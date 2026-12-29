import Quartic.SixLabels
namespace Quartic.Six.Rows
open Finset B1 Neon
variable {V : Type} {g : V → V → Prop} {p x y z a b c : V} {r : Six.Rows g p}

def Weak (r : Six.Rows g p) (x : V) := g p x ∧ p ∉ r.C x

def Dart (r : Six.Rows g p) (x a : V) := a ∈ r.C x ∧ x ∉ r.C a ∧ a ≠ p

theorem Dart.outer (d : r.Dart x a) : r.Outer x a := ⟨d.1,fun e => d.2.1 (r.opposite d.1 e).1⟩
theorem Dart.center (d : r.Dart x a) : r.Center a := r.receives d.outer d.2.2

theorem Dart.split (d : r.Dart x a) (n : r.Reg x) : ¬r.Center x :=
  fun c => d.2.1 (r.regSend n d.outer c).2

theorem Dart.fork (d : r.Dart x a) (c : r.Center x) : r.Fork x := ⟨r.np d.1,fun n => d.split n c⟩

theorem Weak.live (d : r.Weak x) : x ≠ p := (sep r.v.s d.1).symm

theorem Weak.blank (d : r.Weak x) : r.Blank x p :=
  ⟨d.2,by rw [r.empty]; simp⟩

theorem Weak.reg (d : r.Weak x) : r.Reg x :=
  r.emptyReg (r.v.s.2 _ _ d.1) d.live d.blank

theorem Weak.free (d : r.Weak x) : ¬r.Center x := r.emptyEnd (r.v.s.2 _ _ d.1) d.blank

theorem Weak.col (d : r.Weak x) (e : g x a) (n : a ≠ p) : a ∈ r.C x :=
  Classical.byContradiction fun o => n (r.spare d.live e o (r.v.s.2 _ _ d.1) d.2)

theorem Weak.apart (d : r.Weak x) (e : r.Weak y) (m : r.C x = r.C y) : x = y := by
  by_contra n
  exact d.2 (r.exactCol d.live n m (r.v.s.2 _ _ d.1) (r.v.s.2 _ _ e.1))

theorem fullAt (i : p ∈ r.C x) (j : p ∈ r.C y) (n : r.C x ≠ r.C y) (h : g p z) :
    r.C z = r.C x ∨ r.C z = r.C y := by
  classical
  obtain ⟨a,d,e⟩ := r.mate (r.np i)
  obtain ⟨b,t,u⟩ := r.mate (r.np j)
  by_contra out
  simp only [not_or] at out
  have m := r.v.d p {z,x,a,y,b} (by
    intro w k
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl|rfl|rfl
    · exact h
    · exact r.v.s.2 _ _ (r.edge i)
    · exact r.v.s.2 _ _ (r.edge (e ▸ i : p ∈ r.C w))
    · exact r.v.s.2 _ _ (r.edge j)
    exact r.v.s.2 _ _ (r.edge (u ▸ j : p ∈ r.C w)))
  simp [d,t,ne_of_apply_ne r.C out.1,ne_of_apply_ne r.C out.2,ne_of_apply_ne r.C (Ne.trans_eq out.1 e),
    ne_of_apply_ne r.C (Ne.trans_eq out.2 u),ne_of_apply_ne r.C n,ne_of_apply_ne r.C (n.trans_eq u),
    ne_of_apply_ne r.C (e.symm.trans_ne n),ne_of_apply_ne r.C ((e.symm.trans_ne n).trans_eq u)] at m

theorem noMix [Fintype V] (t : r.End x) (f : r.Fork y) : False := by
  obtain ⟨a,s,n⟩ := r.anotherEnd t
  rcases fullAt t.2 s.2 n (r.v.s.2 _ _ (r.edge (r.forkDrop f))) with e|e
  · exact f.2 (r.regSame t.1 e.symm)
  exact f.2 (r.regSame s.1 e.symm)

theorem noThird (i : p ∈ r.C x) (j : p ∈ r.C y) (n : r.C x ≠ r.C y)
    (w : r.Weak z) : False := by
  rcases fullAt i j n w.1 with e|e
  · exact w.2 (e.symm ▸ i)
  exact w.2 (e.symm ▸ j)

structure Bare (r : Six.Rows g p) (x u v y : V) extends Quad g x u v y where
  left : r.C x ≠ r.C v
  right : r.C u ≠ r.C y

namespace Bare
theorem rot (l : r.Bare x a b y) : r.Bare a b y x :=
  ⟨l.toQuad.rot,l.right,l.left.symm⟩

theorem rev (l : r.Bare x a b y) : r.Bare y b a x :=
  ⟨(l.toQuad.rev r.v.s).rot.rot,l.right.symm,l.left.symm⟩

theorem lone (l : r.Bare x a b y) (i : a ∈ r.C x) (j : y ∈ r.C x) : False := by
  obtain ⟨t,n,e⟩ := r.mate (r.np i)
  have w : t ≠ b := fun m => l.left (m ▸ e)
  exact l.right (r.richEq ⟨l.f,x,t,b,⟨r.v.s.2 _ _ l.a,l.d⟩,
    ⟨r.v.s.2 _ _ (r.edge (e ▸ i : a ∈ r.C t)),
      r.v.s.2 _ _ (r.edge (e ▸ j : y ∈ r.C t))⟩,⟨l.b,r.v.s.2 _ _ l.c⟩,n,l.e,w⟩)

theorem one (l : r.Bare x a b y) (n : x ≠ p) (j : y ∉ r.C x) : a ∈ r.C x :=
  Classical.byContradiction fun i => l.f (r.spare n l.a i (r.v.s.2 _ _ l.d) j)

theorem headed [Fintype V] (l : r.Bare p x z y) (i : z ∈ r.C x) : r.Weak x ∧ r.Weak y := by
  have w : r.Weak x := ⟨l.a,l.rot.lone i⟩
  refine ⟨w,r.v.s.2 _ _ l.d,?_⟩
  intro j
  have yz : z ∉ r.C y := l.rot.rot.rot.lone j
  have zy : y ∈ r.C z := by
    by_contra out
    have t : r.End y := ⟨r.emptyReg (r.v.s.2 _ _ l.c) (sep r.v.s l.d) ⟨yz,out⟩,j⟩
    obtain ⟨b,m,n⟩ := r.anotherEnd t
    exact noThird j m.2 n w
  have f := (show r.Dart z y from ⟨zy,yz,(sep r.v.s l.d)⟩)
  have fy : r.Fork y := ⟨sep r.v.s l.d,fun n => r.terminal n j f.center⟩
  have dx : r.Dart x z := ⟨i,fun k => l.rot.rot.lone zy k,l.e.symm⟩
  have fz := f.fork dx.center
  exact noThird (r.forkDrop fz) j (r.other zy).symm w

theorem bothWeak [Fintype V] (l : r.Bare p x z y) : r.Weak x ∧ r.Weak y := by
  by_cases hx : p ∈ r.C x
  · by_cases hy : p ∈ r.C y
    · have zx : z ∉ r.C x := fun i => l.rot.lone i hx
      have zy : z ∉ r.C y := l.rot.rot.rot.lone hy
      have h1 : x ∈ r.C z → r.Fork x := fun i =>
        ⟨(sep r.v.s l.a).symm,fun n => r.terminal n hx
          (show r.Dart z x from ⟨i,zx,(sep r.v.s l.a).symm⟩).center⟩
      by_cases k : x ∈ r.C z
      · have f := h1 k
        have ny : r.Blank y z := ⟨zy,fun i => l.rot.rot.lone i k⟩
        exact (noMix ⟨r.emptyReg (r.v.s.2 _ _ l.c) (sep r.v.s l.d) ny,hy⟩ f).elim
      have i := l.rot.rot.one l.e.symm k
      have f : r.Fork y := ⟨sep r.v.s l.d,fun n => r.terminal n hy
        (show r.Dart z y from ⟨i,zy,sep r.v.s l.d⟩).center⟩
      exact (noMix ⟨r.emptyReg l.b (sep r.v.s l.a).symm ⟨zx,k⟩,hx⟩ f).elim
    exact (l.rev.rot.rot.rot.headed (l.rev.one (sep r.v.s l.d) hy)).symm
  exact l.headed (l.rot.one (sep r.v.s l.a).symm hx)

theorem someBlank (l : r.Bare x a b y) (nx : x ≠ p) (na : a ≠ p) (nb : b ≠ p) (ny : y ≠ p) :
    r.Blank x a ∨ r.Blank a b ∨ r.Blank b y ∨ r.Blank y x := by
  have dir {u v} (o : ¬r.Blank u v) : v ∈ r.C u ∨ u ∈ r.C v := by
    by_cases k : v ∈ r.C u
    · exact .inl k
    exact .inr (Classical.byContradiction fun i => o ⟨k,i⟩)
  have loop {x a b y} (l : r.Bare x a b y) (nx : x ≠ p) (na : a ≠ p) (nb : b ≠ p) (ny : y ≠ p)
      (i : a ∈ r.C x) (j : b ∈ r.C a) (k : y ∈ r.C b) (m : x ∈ r.C y) : False := by
    have u : r.Dart x a := ⟨i,l.rot.lone j,na⟩
    have v : r.Dart a b := ⟨j,l.rot.rot.lone k,nb⟩
    have w : r.Dart b y := ⟨k,l.rot.rot.rot.lone m,ny⟩
    have t : r.Dart y x := ⟨m,l.lone i,nx⟩
    have d := r.forkDrop (u.fork t.center)
    have e := r.forkDrop (v.fork u.center)
    have f := r.forkDrop (w.fork v.center)
    rcases fullAt d e (r.other i).symm (r.v.s.2 _ _ (r.edge f)) with o|o
    · exact l.left o.symm
    exact r.other j o
  by_contra fail
  have h := dir (show ¬r.Blank x a from fun w => fail (.inl w))
  have k := dir (show ¬r.Blank a b from fun w => fail (.inr (.inl w)))
  have m := dir (show ¬r.Blank b y from fun w => fail (.inr (.inr (.inl w))))
  have i := dir (show ¬r.Blank y x from fun w => fail (.inr (.inr (.inr w))))
  rcases h with h|h
  · have u := i.resolve_right (l.lone h)
    have t := m.resolve_right (l.rot.rot.rot.lone u)
    exact loop l nx na nb ny h (k.resolve_right (l.rot.rot.lone t)) t u
  have j := k.resolve_left (fun e => l.rot.lone e h)
  have t := m.resolve_left (fun e => l.rot.rot.lone e j)
  exact loop l.rev ny nb na nx t j h (i.resolve_left (fun e => l.rot.rot.rot.lone e t))

end Bare
end Quartic.Six.Rows

