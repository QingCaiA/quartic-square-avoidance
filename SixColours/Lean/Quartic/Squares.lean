import Quartic.Classes
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {x y z w : V}

abbrev Edge (V : Type) := Finset V
abbrev Board (V : Type) := Finset (Edge V) × Finset (Edge V)

def Live (g : V → V → Prop) (e : Edge V) := ∃ x y, g x y ∧ e = {x,y}

structure Quad (g : V → V → Prop) (x y z w : V) : Prop where
  a : g x y
  b : g y z
  c : g z w
  d : g w x
  e : x ≠ z
  f : y ≠ w

omit [DecidableEq V] in
theorem Quad.rot (s : Quad g x y z w) : Quad g y z w x := ⟨s.b,s.c,s.d,s.a,s.f,s.e.symm⟩

omit [DecidableEq V] in
theorem Quad.rev (s : Quad g x y z w) (h : Simple g) : Quad g y x w z :=
  ⟨h.2 _ _ s.a,h.2 _ _ s.d,h.2 _ _ s.c,h.2 _ _ s.b,s.f,s.e⟩

omit [DecidableEq V] in
theorem sep (h : Simple g) (e : g x y) : x ≠ y := by
  rintro rfl
  exact h.1 _ e

noncomputable def tile (x y z w : V) : Board V :=
  ({{x,y},{z,w}},{{y,z},{w,x}})

abbrev Link (g : V → V → Prop) :=
  {l : Board V // ∃ x y z w, Quad g x y z w ∧ l = tile x y z w}

noncomputable def link (s : Quad g x y z w) : Link g :=
  ⟨tile x y z w,x,y,z,w,s,rfl⟩

noncomputable def side (l : Link g) : Finset (Edge V) := l.val.1

noncomputable def flip (l : Link g) : Link g := by
  refine ⟨l.val.swap,?_⟩
  obtain ⟨⟨a,b⟩,x,y,z,w,t,h⟩ := l
  simp only [tile,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨_,_,_,_,t.rot,Prod.ext rfl (pair_comm _ _)⟩

theorem flip_link (s : Quad g x y z w) : flip (link s) = link s.rot :=
  Subtype.ext (Prod.ext rfl (pair_comm _ _))

theorem invol (g : V → V → Prop) : Function.Involutive (flip (g := g)) :=
  fun _ => Subtype.ext rfl

theorem turn (s : Quad g x y z w) : link s.rot.rot = link s :=
  Subtype.ext (Prod.ext (pair_comm _ _) (pair_comm _ _))

theorem reverse_link (s : Quad g x y z w) (h : Simple g) : link (s.rev h) = link s := by
  apply Subtype.ext
  change tile y x w z = tile x y z w
  unfold tile
  rw [pair_comm y x,pair_comm w z,pair_comm x w,pair_comm z y,
    pair_comm ({w,x} : Edge V) {y,z}]

theorem corner (s : Quad g x y z w) (h : Simple g) : ({x,y} : Edge V) ≠ {z,w} := by
  intro eq
  have xx : x ∈ ({z,w} : Edge V) := eq ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at xx
  exact xx.elim s.e (sep h s.d).symm

theorem width (h : Simple g) (l : Link g) : (side l).card = 2 := by
  obtain ⟨l,x,y,z,w,s,rfl⟩ := l
  exact card_pair (corner s h)

theorem different (h : Simple g) (l : Link g) : l ≠ flip l := by
  obtain ⟨l,x,y,z,w,s,rfl⟩ := l
  intro eq
  have sides : (tile x y z w).1 = (tile x y z w).2 := congrArg side eq
  have mem : ({x,y} : Edge V) ∈ (tile x y z w).2 := by
    rw [← sides]
    exact mem_insert_self _ _
  change ({x,y} : Edge V) ∈ ({{y,z},{w,x}} : Finset (Edge V)) at mem
  rw [mem_insert,mem_singleton] at mem
  rcases mem with m|m
  · have u : x ∈ ({y,z} : Edge V) := m ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at u
    exact u.elim (sep h s.a) s.e
  · have u : y ∈ ({w,x} : Edge V) := m ▸ (by simp : y ∈ ({x,y} : Edge V))
    simp only [mem_insert,mem_singleton] at u
    exact u.elim s.f (sep h s.a).symm

theorem start (h : Simple g) {l : Link g} (ex : ({x,y} : Edge V) ∈ side l) :
    ∃ z w, ∃ s : Quad g x y z w, l = link s := by
  suffices ∃ a b c d, ∃ s : Quad g a b c d, l = link s ∧ ({x,y} : Edge V) = {a,b} by
    obtain ⟨a,b,c,d,s,rfl,eq⟩ := this
    have u : x ∈ ({a,b} : Edge V) := eq ▸ mem_insert_self _ _
    have v : y ∈ ({a,b} : Edge V) := eq ▸ (by simp : y ∈ ({x,y} : Edge V))
    have ne : x ≠ y := by
      have co := congrArg Finset.card eq
      rw [card_pair (sep h s.a)] at co
      exact fun e => by subst y; simp at co
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨_,_,s,rfl⟩
    · exact ⟨_,_,s.rev h,(reverse_link s h).symm⟩
    · exact (ne rfl).elim
  obtain ⟨l,a,b,c,d,s,rfl⟩ := l
  change ({x,y} : Edge V) ∈ ({{a,b},{c,d}} : Finset (Edge V)) at ex
  rw [mem_insert,mem_singleton] at ex
  rcases ex with u|u
  · exact ⟨_,_,_,_,s,rfl,u⟩
  · exact ⟨_,_,_,_,s.rot.rot,(turn s).symm,u⟩

theorem live_side {l : Link g} {e} (he : e ∈ side l) : Live g e := by
  obtain ⟨l,x,y,z,w,s,rfl⟩ := l
  change e ∈ ({{x,y},{z,w}} : Finset (Edge V)) at he
  rw [mem_insert,mem_singleton] at he
  rcases he with e|e
  · exact ⟨_,_,s.a,e⟩
  · exact ⟨_,_,s.c,e⟩

end Quartic
