import Quartic.Reattach
namespace Quartic.Fan
open Finset
variable {V : Type} {g K : V → V → Prop} {x i j p r a b u v : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

structure Box (g : V → V → Prop) (x a b u v : V) : Prop where
  ab : dropAt g x a b
  bu : dropAt g x b u
  uv : dropAt g x u v
  va : dropAt g x v a
  au : a ≠ u
  bv : b ≠ v

theorem Box.rot (w : Box g x a b u v) : Box g x b u v a :=
  ⟨w.bu,w.uv,w.va,w.ab,w.bv,w.au.symm⟩
theorem Box.rev (s : Simple g) (w : Box g x a b u v) : Box g x b a v u :=
  ⟨back s w.ab,back s w.va,back s w.uv,back s w.bu,w.bv,w.au⟩

structure Route (g : V → V → Prop) (x : V) (c : V → V → Fin q) (P : V → V → V → V → Prop) : Prop where
  proper : Proper (dropAt g x) c
  box : ∀ ⦃a b u v⦄, P a b u v → Box g x a b u v
  color : ∀ ⦃a b u v⦄, P a b u v → c a b = c u v
  half : ∀ ⦃a b u v⦄, P a b u v → P u v a b
  rev : ∀ ⦃a b u v⦄, P a b u v → P b a v u
  split : ∀ ⦃a b u v⦄, P a b u v → ¬P b u v a
  cover : ∀ ⦃a b u v⦄, Box g x a b u v → P a b u v ∨ P b u v a

def mark (P : V → V → V → V → Prop) (a b : V) := ∃ u v, P a b u v

theorem Route.kept (t : Route g x c P) : Kept g x c (mark P) := by
  refine ⟨t.proper,?_,?_,?_⟩
  · rintro a b ⟨u,v,h⟩; exact ⟨v,u,t.rev h⟩
  · rintro a b ⟨u,v,h⟩; exact (t.box h).ab
  intro a b u v s l m n e f
  rcases t.cover ⟨s,l,m,n,e,f⟩ with h|h
  · exact .inl ⟨⟨_,_,h⟩,⟨_,_,t.half h⟩,t.color h⟩
  exact .inr ⟨⟨_,_,h⟩,⟨_,_,t.half h⟩,t.color h⟩

/-- Select by a well-defined choice on the unordered pair of available diagonals. -/
theorem select (s : Simple g) (h : Proper (dropAt g x) c) (t : Safe (dropAt g x) c) :
    ∃ P, Route g x c P := by
  classical
  let pair (a b u v : V) : Finset (Finset V) := {{a,b},{u,v}}
  let best (F : Finset (Finset (Finset V))) : Finset (Finset V) :=
    if m : F.Nonempty then m.choose else ∅
  have mem (X Y : Finset (Finset V)) : best {X,Y} = X ∨ best {X,Y} = Y := by
    have w : ({X,Y} : Finset (Finset (Finset V))).Nonempty := ⟨X,by simp⟩
    have k : best {X,Y} ∈ ({X,Y} : Finset (Finset (Finset V))) := by
      simp only [best,dif_pos w]; exact w.choose_spec
    simpa using k
  let P a b u v := Box g x a b u v ∧ c a b = c u v ∧
    (c b u ≠ c v a ∨ best {pair a b u v,pair b u v a} = pair a b u v)
  have swap (a b u v) : pair u v a b = pair a b u v := pair_comm _ _
  have flip (a b u v) : pair b a v u = pair a b u v := by
    unfold pair; rw [pair_comm b a,pair_comm v u]
  refine ⟨P,h,fun {_ _ _ _} m => m.1,fun {_ _ _ _} m => m.2.1,?_,?_,?_,?_⟩
  · rintro a b u v ⟨w,e,k⟩
    refine ⟨w.rot.rot,e.symm,?_⟩
    rw [swap a b u v,swap b u v a]
    exact k.imp Ne.symm id
  · rintro a b u v ⟨w,e,k⟩
    refine ⟨w.rev s,?_,?_⟩
    · rw [←h.sym w.ab,←h.sym w.uv,e]
    rw [←h.sym w.va,←h.sym w.bu,flip a b u v,flip v a b u,swap b u v a]
    exact k.imp Ne.symm id
  · rintro a b u v ⟨w,e,k⟩ ⟨_,f,l⟩
    have y := k.resolve_left (fun a' => a' f)
    have z := l.resolve_left (fun a' => a' e.symm)
    rw [swap a b u v,pair_comm (pair b u v a)] at z
    have m : ({a,b} : Finset V) ∈ pair b u v a := by rw [←z,y];simp [pair]
    simp only [pair,mem_insert,mem_singleton] at m
    rcases m with m|m
    · have : a ∈ ({b,u} : Finset V) := m ▸ mem_insert_self a {b}
      simp [w.au,Ne.symm (away s w.ab.1)] at this
    have : b ∈ ({v,a} : Finset V) := m ▸ mem_insert_of_mem (mem_singleton_self b)
    simp [w.bv,away s w.ab.1] at this
  intro a b u v w
  by_cases e : c a b = c u v
  · by_cases f : c b u = c v a
    · rcases mem (pair a b u v) (pair b u v a) with m|m
      · exact .inl ⟨w,e,.inr m⟩
      right
      refine ⟨w.rot,f,.inr ?_⟩
      rw [swap a b u v,pair_comm (pair b u v a),m]
    exact .inl ⟨w,e,.inl f⟩
  exact .inr ⟨w.rot,(t w.ab w.bu w.uv w.va w.au w.bv).resolve_left e,.inl (Ne.symm e)⟩

end Quartic.Fan
