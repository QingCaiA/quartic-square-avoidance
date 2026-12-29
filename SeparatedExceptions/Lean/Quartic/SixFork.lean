import Quartic.SixGaps
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}
  {f : V → Fin 6} {J : Prop}

noncomputable def mateOf (r : Six.Rows g p) (x : V) : V := by
  classical
  exact if i : x ≠ p then Classical.choose (r.mate i) else p

theorem Fork.mate (n : r.Fork x) : x ≠ r.mateOf x ∧ r.C x = r.C (r.mateOf x) := by
  classical
  rw [mateOf,dif_pos n.1]
  exact Classical.choose_spec (r.mate n.1)

theorem Fork.other (n : r.Fork x) : r.Fork (r.mateOf x) := r.forkSame n n.mate.2

theorem Fork.eq (n : r.Fork x) (d : x ≠ y) (e : r.C x = r.C y) : r.mateOf x = y :=
  r.thin (r.forkDrop n) n.mate.1 n.mate.2 d e

theorem Fork.back (n : r.Fork x) : r.mateOf (r.mateOf x) = x :=
  n.other.eq n.mate.1.symm n.mate.2.symm

theorem Fork.adj (n : r.Fork x) : g p x := r.v.s.2 _ _ (r.edge (r.forkDrop n))

theorem Fork.dart (n : r.Fork x) (i : r.Dart x a) : r.Pin (r.mateOf x) a := by
  obtain ⟨y,d,l,e⟩ := i.pin
  rw [n.eq l e]; exact d

theorem Fork.off (n : r.Fork x) (i : r.Pin x a) : r.Dart (r.mateOf x) a := by
  have j := r.pinMate i.flip n.mate.1 n.mate.2
  exact ⟨j.2.2,j.2.1,i.flip.live⟩

noncomputable def gate (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) (x : V) : Fin 6 := by
  classical
  exact if J then f (r.mateOf x) else 0
noncomputable def sent (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) (x : V) : Fin 6 := by
  classical
  exact if J then 1 else f (r.mateOf x)
noncomputable def forkInk (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) (x y : V) : Fin 6 := by
  classical
  exact if y = p then f x else if x ∈ r.C y then r.gate J f x else r.sent J f x

structure Spine (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) : Prop where
  fork : ∀ ⦃x⦄, p ∈ r.C x → r.Fork x
  inj : ∀ ⦃x y⦄, g p x → g p y → f x = f y → x = y
  high : ∀ ⦃x⦄, r.Fork x → f x ≠ 0 ∧ f x ≠ 1
  barrier : ∀ ⦃x y⦄, r.Fork x → r.Fork y → r.Outer x y → ¬J

theorem forkP (J f) : r.forkInk J f x p = f x := by simp [forkInk]
theorem Pin.ink (o : r.Pin x a) (J f) : r.forkInk J f x a = r.gate J f x := by
  simp [forkInk,o.flip.live,o.2]
theorem Dart.ink (o : r.Dart x a) (J f) : r.forkInk J f x a = r.sent J f x := by
  simp [forkInk,o.2.2,o.2.1]

namespace Spine
variable (s : r.Spine J f)
include s

theorem distinct (n : r.Fork x) : f x ≠ f (r.mateOf x) :=
  fun e => n.mate.1 (s.inj n.adj n.other.adj e)

theorem actual (n : r.Fork x) :
    f x ≠ r.gate J f x ∧ f x ≠ r.sent J f x ∧ r.gate J f x ≠ r.sent J f x := by
  classical
  by_cases h : J
  · simp only [gate,sent,if_pos h]
    exact ⟨s.distinct n,(s.high n).2,(s.high n.other).2⟩
  simp only [gate,sent,if_neg h]
  exact ⟨(s.high n).1,s.distinct n,(s.high n.other).1.symm⟩

theorem proper (n : r.Fork x) (i : y ∈ r.C x) (j : z ∈ r.C x)
    (e : r.forkInk J f x y = r.forkInk J f x z) : y = z := by
  classical
  obtain ⟨a,b,k,l,d,t⟩ := r.forkPair n n.mate.1 n.mate.2
  rw [t] at i j
  have da : r.Dart x b := by have o := n.other.off l; rwa [n.back] at o
  obtain ⟨v,w,u⟩ := s.actual n
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
    first | rfl | simp only [k.ink J f,da.ink J f,forkP,v,w,u,v.symm,w.symm,u.symm] at e

omit s in
theorem cross (n : r.Fork x) (i : r.Pin x a) (j : r.Pin (r.mateOf x) b) :
    r.forkInk J f x a = r.forkInk J f (r.mateOf x) b ∨
    r.forkInk J f x b = r.forkInk J f (r.mateOf x) a := by
  classical
  by_cases h : J
  · have d := n.other.off j; rw [n.back] at d
    right; rw [d.ink,(n.off i).ink]; simp [sent,h]
  left; rw [i.ink,j.ink]; simp [gate,h]

omit s in
theorem diag (n : r.Fork x) (d : x ≠ y) (m : r.C x = r.C y) (i : a ∈ r.C x) (j : b ∈ r.C x)
    (l : a ≠ b) : r.forkInk J f x a = r.forkInk J f y b ∨ r.forkInk J f x b = r.forkInk J f y a := by
  classical
  rw [← n.eq d m]
  obtain ⟨u,v,k,w,t,e⟩ := r.forkPair n n.mate.1 n.mate.2
  have dv := n.other.off w; rw [n.back] at dv
  have up : r.forkInk J f x u = r.forkInk J f (r.mateOf x) p ∨
      r.forkInk J f x p = r.forkInk J f (r.mateOf x) u := by
    rw [forkP,forkP,k.ink,(n.off k).ink]
    by_cases h : J <;> simp [h,gate,sent,n.back]
  have vp : r.forkInk J f x v = r.forkInk J f (r.mateOf x) p ∨
      r.forkInk J f x p = r.forkInk J f (r.mateOf x) v := by
    rw [forkP,forkP,dv.ink,w.ink]
    by_cases h : J <;> simp [h,gate,sent,n.back]
  have uv := cross (J := J) (f := f) n k w
  simp only [e,mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
    first | exact (l rfl).elim | exact up | exact up.symm | exact vp | exact vp.symm | exact uv | exact uv.symm

theorem across (n : r.Fork x) (m : r.Fork y) (d : r.Dart x y) (_i : z ∈ r.C y) :
    r.forkInk J f y z ≠ r.sent J f x := by
  classical
  have e := s.barrier n m d.outer
  have t : f y ≠ f (r.mateOf x) := fun k => r.other d.1
    ((congrArg r.C (s.inj m.adj n.other.adj k)).trans n.mate.2.symm)
  have u : f (r.mateOf y) ≠ f (r.mateOf x) := fun k => r.other d.1
    (m.mate.2.trans ((congrArg r.C (s.inj m.other.adj n.other.adj k)).trans n.mate.2.symm))
  have v := (s.high n.other).1
  simp only [forkInk,gate,sent,if_neg e]
  split_ifs <;> first | exact t | exact u | exact v.symm

end Spine
end Quartic.Six.Rows

