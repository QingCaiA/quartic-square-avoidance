import Quartic.SixPathEnd
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} {g : V → V → Prop} {p x y z i j a b d l : V} {r : Six.Rows g p}

theorem Dart.pin (o : r.Dart x a) : ∃ y, r.Pin y a ∧ x ≠ y ∧ r.C x = r.C y := by
  obtain ⟨y,e,m⟩ := r.outerPin o.outer o.2.2
  exact ⟨_,m,fun l => o.2.1 (l.symm ▸ m.2),e.symm⟩

theorem Dart.uniq (o : r.Dart x a) (v : r.Dart x b) : a = b := by
  obtain ⟨y,d,e⟩ := r.mate (r.np o.1)
  exact r.pinUnique ((r.outEither o.outer o.2.2 d e).resolve_left (fun k => o.2.1 k.2))
    ((r.outEither v.outer v.2.2 d e).resolve_left (fun k => v.2.1 k.2))

theorem Dart.other (o : r.Dart x a) (v : r.Dart y a) : x = y :=
  r.spare o.2.2 (r.v.s.2 _ _ (r.edge o.1)) o.2.1 (r.v.s.2 _ _ (r.edge v.1)) v.2.1

theorem Dart.near (o : r.Dart x a) (m : r.Pin a b) : r.C x = r.C b := by
  obtain ⟨_,k,_,e⟩ := o.pin
  exact e.trans (congrArg r.C (r.pinUnique k.flip m))

theorem Dart.next (o : r.Dart x a) (h : r.Gap x y) (v : r.Dart a b)
    (e : r.Inside y b) (d : r.Dart y i) : r.C i ≠ r.C a := by
  intro m
  obtain ⟨z,l,n,f⟩ := v.pin
  by_cases ia : i = a
  · subst i
    exact Quartic.sep r.v.s h.2.2.1 (o.other d)
  have fa := v.fork o.center
  have iz := r.thin (r.forkDrop fa) (Ne.symm ia) m.symm n f
  subst i
  have eq := d.near l
  exact e.1 (e.2.symm.trans eq.symm)

structure ViaO (r : Six.Rows g p) (x a b y : V) : Prop where
  i : r.Dart x a
  j : r.Dart y b
  t : r.Inside a b

structure ViaF (r : Six.Rows g p) (x a b y : V) : Prop where
  i : r.Dart x a
  j : r.Dart a b
  t : r.Inside y b

theorem ViaO.rev (o : r.ViaO x a b y) : r.ViaO y b a x := ⟨o.j,o.i,o.t.rev⟩
theorem ViaF.fork (o : r.ViaF x a b y) : r.Fork a := o.j.fork o.i.center

variable {c : Tint V}
def Want (r : Six.Rows g p) (c : Tint V) (x y : V) (u : Fin 6) : Prop :=
  ∃ a b, (r.ViaO x a b y ∨ (r.ViaF x a b y ∧ c x a ≠ c y b)) ∧ u = c a b

def Ask (r : Six.Rows g p) (c : Tint V) (x y : V) (u : Fin 6) : Prop :=
  r.Want c x y u ∨ r.Want c y x u

structure Requests (r : Six.Rows g p) (c : Tint V) : Prop where
  inside : ∀ ⦃x y⦄, r.Inside x y → c x y = c y x
  normal : ∀ ⦃x a b y k⦄, r.Gap x y → r.ViaO x a b y → k ∈ r.C x → c x k ≠ c a b
  first : ∀ ⦃x a b y k⦄, r.Gap x y → r.ViaF x a b y → c x a ≠ c y b →
    k ∈ r.C x → c x k ≠ c a b
  last : ∀ ⦃x a b y k⦄, r.Gap x y → r.ViaF x a b y → c x a ≠ c y b →
    k ∈ r.C y → c y k ≠ c a b
  clash : ∀ ⦃x a b y i j⦄, r.Gap x y → r.ViaF x a b y → r.ViaF y i j x → c a b = c i j
  small : ∀ ⦃x a b y i j⦄, r.Gap x y → r.Gap a b → r.Inside x a → r.Inside y b →
    r.Dart x i → (r.Dart y j ∨ r.Center j ∧ r.Inside y j) → c x a = c y b

theorem Want.agree {u v} (a : r.Want c x y u) (b : r.Want c x y v) : u = v := by
  obtain ⟨i,j,m,rfl⟩ := a
  obtain ⟨k,l,n,rfl⟩ := b
  rcases m with m|⟨m,_⟩ <;> rcases n with n|⟨n,_⟩ <;>
    have eq := m.i.uniq n.i <;> subst k
  · rw [m.j.uniq n.j]
  · exact (n.fork.2 m.t.1).elim
  · exact (m.fork.2 n.t.1).elim
  rw [m.j.uniq n.j]

namespace Requests
variable (s : r.Requests c) {u v : Fin 6}
include s

theorem agree (e : r.Gap x y) (l : r.Want c x y u) (m : r.Want c y x v) : u = v := by
  obtain ⟨a,b,h,rfl⟩ := l
  obtain ⟨i,j,k,rfl⟩ := m
  rcases h with t|⟨t,o⟩
  · exact (s.inside t.t).trans (Want.agree ⟨b,a,Or.inl t.rev,rfl⟩ ⟨i,j,k,rfl⟩)
  rcases k with w|⟨w,_⟩
  · exact (Want.agree (show r.Want c x y (c a b) from ⟨a,b,Or.inr ⟨t,o⟩,rfl⟩)
      ⟨j,i,Or.inl w.rev,rfl⟩).trans (s.inside w.t.rev)
  exact s.clash e t w

theorem unique (e : r.Gap x y) (a : r.Ask c x y u) (b : r.Ask c x y v) : u = v := by
  rcases a with a|a <;> rcases b with b|b
  · exact a.agree b
  · exact s.agree e a b
  · exact s.agree e.rev a b
  exact a.agree b

theorem away (e : r.Gap x y) (d : r.Ask c x y u) (m : z ∈ r.C x) : c x z ≠ u := by
  rcases d with ⟨a,b,t,rfl⟩|⟨a,b,t,rfl⟩
  · rcases t with t|⟨t,n⟩
    · exact s.normal e t m
    exact s.first e t n m
  rcases t with t|⟨t,n⟩
  · rw [s.inside t.t]; exact s.normal e t.rev m
  exact s.last e.rev t n m

theorem twice (e : r.Gap x y) (d : r.Gap a b) (t : r.Inside x a) (w : r.Inside y b)
    (h : r.Ask c x y u) : c x a = c y b := by
  rcases h with ⟨i,j,o,_⟩|⟨i,j,o,_⟩
  · rcases o with o|⟨o,_⟩
    · exact s.small e d t w o.i (.inl o.j)
    exact s.small e d t w o.i (.inr ⟨o.j.center,o.t⟩)
  symm
  rcases o with o|⟨o,_⟩
  · exact s.small e.rev d.rev w t o.i (.inl o.j)
  exact s.small e.rev d.rev w t o.i (.inr ⟨o.j.center,o.t⟩)

end Requests
end Quartic.Six.Rows

