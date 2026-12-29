import Quartic.PackBoard

namespace Quartic.Pack
open Finset Neon
variable {V : Type} {g : V → V → Prop}

abbrev Star (g : V → V → Prop) := {p // Poor g p}
abbrev Rest (g : V → V → Prop) := {x // ¬Poor g x}
abbrev At (p : Star g) := {x // g p x}
abbrev base (g : V → V → Prop) (x y : Rest g) := g x y

theorem alone (a : Spaced g 5) (p : Star g) {x} (e : g p x) (s : Simple g) : ¬ Poor g x := by
  intro t
  have n : p.val ≠ x := fun w => s.1 x (w ▸ e)
  exact (by decide : ¬5 ≤ 1) (a p.property t n 1 ⟨_,e,rfl⟩)

theorem common (a : Spaced g 5) (s : Simple g) {p q x} (i : Poor g p) (j : Poor g q)
    (e : g p x) (l : g q x) : p = q := by
  apply Classical.byContradiction
  intro n
  exact (by decide : ¬5 ≤ 2) (a i j n 2 ⟨_,e,_,s.2 _ _ l,rfl⟩)

noncomputable def port (a : Spaced g 5) (s : Simple g) (p : Star g) (i : At p) : Rest g :=
  ⟨i.val,alone a p i.property s⟩

theorem glue (a : Spaced g 5) (s : Simple g) (c : Rest g → Rest g → Fin 6)
    (h : Proper (base g) c) (t : Safe (base g) c)
    (r : ∀ p : Star g, At p → Fin 6) (inj : ∀ p, Function.Injective (r p))
    (miss : ∀ p i z, base g (port a s p i) z → c (port a s p i) z ≠ r p i)
    (hit : ∀ p i j z, i ≠ j → base g (port a s p i) z → base g (port a s p j) z →
      r p j = c (port a s p i) z ∨ r p i = c (port a s p j) z) : Free g 6 := by
  classical
  let f (x y : V) := if u : Poor g x then
      if i : g x y then r ⟨x,u⟩ ⟨y,i⟩ else 0
    else if v : Poor g y then
      if i : g y x then r ⟨y,v⟩ ⟨x,i⟩ else 0
    else c ⟨x,u⟩ ⟨y,v⟩
  have old {x y} (u : ¬Poor g x) (v : ¬Poor g y) : f x y = c ⟨x,u⟩ ⟨y,v⟩ := by simp [f,u,v]
  have px {p x} (u : Poor g p) (i : g p x) : f p x = r ⟨p,u⟩ ⟨x,i⟩ := by simp [f,u,i]
  have xp {p x} (u : Poor g p) (i : g p x) : f x p = r ⟨p,u⟩ ⟨x,i⟩ := by
    simp [f,u,i,alone a ⟨p,u⟩ i s]
  have sy {x y} (i : g x y) : f x y = f y x := by
    by_cases u : Poor g x
    · rw [px u i,xp u i]
    by_cases v : Poor g y
    · rw [xp v (s.2 _ _ i),px v (s.2 _ _ i)]
    rw [old u v,old v u]
    exact h.sym i
  have dis {p x y} (u : Poor g p) (i : g x p) (j : g x y) (v : ¬Poor g y) : f x y ≠ f x p := by
    rw [xp u (s.2 _ _ i),old (alone a ⟨p,u⟩ (s.2 _ _ i) s) v]
    exact miss ⟨p,u⟩ ⟨x,s.2 _ _ i⟩ ⟨y,v⟩ j
  have sq {p y z w} (u : Poor g p) (l : Quad g p y z w) :
      f p y = f z w ∨ f y z = f w p := by
    have vz : ¬Poor g z := fun k => l.e (common a s u k l.a (s.2 _ _ l.b))
    have vy := alone a ⟨p,u⟩ l.a s
    have vw := alone a ⟨p,u⟩ (s.2 _ _ l.d) s
    rw [px u l.a,sy l.c,old vw vz,old vy vz,xp u (s.2 _ _ l.d)]
    exact (hit ⟨p,u⟩ ⟨y,l.a⟩ ⟨w,s.2 _ _ l.d⟩ ⟨z,vz⟩
      (fun e => l.f (congrArg Subtype.val e)) l.b (s.2 _ _ l.c)).symm.imp_right Eq.symm
  refine ⟨f,⟨fun {_ _} => sy,?_⟩,?_⟩
  · intro x y z i j e
    by_cases u : Poor g x
    · rw [px u i,px u j] at e
      exact congrArg Subtype.val (inj _ e)
    by_cases v : Poor g y
    · by_cases w : Poor g z
      · exact common a s v w (s.2 _ _ i) (s.2 _ _ j)
      exact (dis v i j w e.symm).elim
    by_cases w : Poor g z
    · exact (dis w j i v e).elim
    rw [old u v,old u w] at e
    exact congrArg Subtype.val (h.inj i j e)
  intro x y z w i j k l n m
  have q : Quad g x y z w := ⟨i,j,k,l,n,m⟩
  by_cases X : Poor g x
  · exact sq X q
  by_cases Y : Poor g y
  · exact (sq Y q.rot).symm.imp_left Eq.symm
  by_cases Z : Poor g z
  · exact (sq Z q.rot.rot).imp Eq.symm Eq.symm
  by_cases W : Poor g w
  · exact (sq W q.rot.rot.rot).symm.imp_right Eq.symm
  rw [old X Y,old Z W,old Y Z,old W X]
  exact t (x := ⟨x,X⟩) (y := ⟨y,Y⟩) (z := ⟨z,Z⟩) (w := ⟨w,W⟩) i j k l
    (fun e => n (congrArg Subtype.val e)) (fun e => m (congrArg Subtype.val e))
end Quartic.Pack
