import Quartic.Triples

namespace Quartic
open Finset
namespace Triple
variable {V : Type} {g : V → V → Prop} {x y z a b c : V}
  {D : V → V → V → V → Prop}

structure Routing (g : V → V → Prop) (D : V → V → V → V → Prop) : Prop where
  rules : ∀ ⦃x y⦄, Rich g x y → Rotor g x y (D x y)
  same : ∀ ⦃x y a b⦄, Rich g x y → D x y a b → D y x b a

theorem routing [Fintype V] (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (nf : NoFour g) : ∃ D, Routing g D := by
  classical
  have get (x y : V) : ∃ f, Rich g x y → Rotor g x y f := by
    by_cases h : Rich g x y
    · obtain ⟨f,k⟩ := local_rotor s d u nf h
      exact ⟨f,fun _ => k⟩
    exact ⟨fun _ _ => False,fun k => (h k).elim⟩
  choose f m using get
  let n := fun x => (Fintype.equivFin V x).val
  refine ⟨fun x y a b => if n x < n y then f x y a b else f y x b a,?_,?_⟩
  · intro x y h
    by_cases e : n x < n y
    · simp only [if_pos e]
      exact m x y h
    simp only [if_neg e]
    have r := m y x h.flip
    exact ⟨fun {_ _} a b v => r.xor b.rev a.rev v.symm,r.back,r.uniq,
      fun {_ _} i j t p q => r.stop j.rev i.rev t q p⟩
  intro x y a b h
  have ne : n x ≠ n y := fun e => h.1 ((Fintype.equivFin V).injective (Fin.ext e))
  by_cases e : n x < n y
  · simp only [if_pos e,if_neg (not_lt_of_ge e.le),imp_self]
  simp only [if_neg e,if_pos (show n y < n x by omega),imp_self]

variable [DecidableEq V] {l m : Link g}

def takes (g : V → V → Prop) (D : V → V → V → V → Prop)
    (x a : V) (l : Link g) :=
  ∃ y b, ∃ p : Quad g x a y b, Rich g x y ∧ D x y a b ∧ l = link p

def chosen (g : V → V → Prop) (D : V → V → V → V → Prop) (l : Link g) :=
  ∃ x a, takes g D x a l

theorem ends (s : Simple g) (r : Routing g D) (h : chosen g D l)
    (e : ({x,a} : Edge V) ∈ side l) : takes g D x a l ∨ takes g D a x l := by
  obtain ⟨i,j,k,t,p,u,v,rfl⟩ := h
  change ({x,a} : Edge V) ∈ ({{i,j},{k,t}} : Finset (Edge V)) at e
  rw [mem_insert,mem_singleton] at e
  rcases e with b|b
  · rcases pairs b.symm (sep s p.a) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨_,_,p,u,v,rfl⟩
    exact .inr ⟨_,_,p,u,v,rfl⟩
  rcases pairs b.symm (sep s p.c) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨_,_,p.rot.rot,u.flip,r.same u v,(turn p).symm⟩
  exact .inr ⟨_,_,p.rot.rot,u.flip,r.same u v,(turn p).symm⟩

theorem at_most (s : Simple g) (d : AtMost g 4) (u : UniqueSide g) (r : Routing g D)
    (i : takes g D x a l) (j : takes g D x a m) : l = m := by
  obtain ⟨y,b,p,v,f,rfl⟩ := i
  obtain ⟨z,c,q,w,k,rfl⟩ := j
  have e := polar_unique s d u v w
  subst z
  have h := (r.rules v).uniq f k
  subst c
  rfl

theorem neighbour (s : Simple g) (d : AtMost g 4) (u : UniqueSide g) (r : Routing g D)
    (i : takes g D x a l) (j : chosen g D m) (ne : l ≠ m)
    (e : ({x,a} : Edge V) ∈ side m) : takes g D a x m ∧ Port g x a := by
  have k := (ends s r j e).resolve_left (fun t => ne (at_most s d u r i t))
  refine ⟨k,?_⟩
  obtain ⟨z,c,p,v,_⟩ := k
  exact ⟨z,v,p.b⟩

theorem sparse (s : Simple g) (d : AtMost g 4) (u : UniqueSide g) (r : Routing g D) :
    Sparse side (chosen g D) := by
  rintro l m n ⟨x,a,y,b,p,v,k,rfl⟩ j h ⟨ne,e,el,em⟩ ⟨dn,f,fl,fn'⟩
  have ta : takes g D x a (link p) := ⟨y,b,p,v,k,rfl⟩
  have tb : takes g D y b (link p) := ⟨x,a,p.rot.rot,v.flip,r.same v k,(turn p).symm⟩
  have block : Port g x a → ¬ Port g y b :=
    (r.rules v).stop ⟨p.a,s.2 _ _ p.b⟩ ⟨s.2 _ _ p.d,p.c⟩ k
  change e ∈ ({{x,a},{y,b}} : Finset (Edge V)) at el
  change f ∈ ({{x,a},{y,b}} : Finset (Edge V)) at fl
  rw [mem_insert,mem_singleton] at el fl
  rcases el with rfl|rfl <;> rcases fl with rfl|rfl
  · exact at_most s d u r (neighbour s d u r ta j ne em).1 (neighbour s d u r ta h dn fn').1
  · exact (block (neighbour s d u r ta j ne em).2 (neighbour s d u r tb h dn fn').2).elim
  · exact (block (neighbour s d u r ta h dn fn').2 (neighbour s d u r tb j ne em).2).elim
  exact at_most s d u r (neighbour s d u r tb j ne em).1 (neighbour s d u r tb h dn fn').1

end Triple
end Quartic

