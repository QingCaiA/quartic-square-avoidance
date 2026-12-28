import Quartic.Test
namespace Quartic
open Finset Growth
namespace Exchange
variable {V I X : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype X]
  {g : V → V → Prop} {R : Edge V → Edge V → Prop} {m : ℕ}

theorem Layout.compress (s : Simple g) (d : AtMost g 4) (a : Layout g R)
    (sz : ∀ e, Live g e → (cell R e).card ≤ m) :
    Free g (m*6+1) := by
  have peel : Peel g (emptyG V) R (m*6+1) := by
    refine ⟨⟨fun _ h => h,fun _ _ h => h⟩,fun {_ _} h => False.elim h,a.eqv,?_,?_,
      fun {_ _ _ _} t => .inr (a.cover t)⟩
    · intro e f h ne
      exact ⟨(a.sep h ne).1,fun ⟨_,_,k,_⟩ => k,(a.sep h ne).2⟩
    intro e h _
    exact Nat.lt_succ_of_le (matching_bound s d (sz _ h) (fun _ k => a.live h k))
  exact (peel_iff s peel (Nat.succ_pos _)).mpr
    ⟨fun _ _ => ⟨0,Nat.succ_pos _⟩,⟨fun h => False.elim h,fun h => False.elim h⟩,
      fun {_ _ _ _} h => False.elim h⟩

noncomputable def fibre (g : V → V → Prop) (tag : Edge V → I) (i : I) := by
  classical exact (edges g).filter (fun e => tag e = i)

/-- The quotient need not be the square system of a graph. Several
different squares are allowed to ask for the very same decision. -/
structure Packets (g : V → V → Prop) (tag : Edge V → I)
    (r : X → Finset I) (swap : X → X) (m : ℕ) : Prop where
  proper : DistinctAt g tag
  bound : ∀ i, (fibre g tag i).card ≤ m
  size : ∀ x, (r x).card = 2
  thin : Thin r
  rev : Function.Involutive swap
  diff : ∀ x, x ≠ swap x
  demand : ∀ ⦃a b c d⦄, Quad g a b c d →
    tag {a,b} = tag {c,d} ∨ tag {b,c} = tag {d,a} ∨
    ∃ x, tag {a,b} ∈ r x ∧ tag {c,d} ∈ r x ∧
      tag {b,c} ∈ r (swap x) ∧ tag {d,a} ∈ r (swap x)
  compatible : ∀ ⦃u v⦄, Live g u → Live g v → u ≠ v → ¬Disjoint u v →
    ∀ x y, tag u ∈ r x → tag v ∈ r y → Over r x y → y = swap x

variable {tag : Edge V → I} {r : X → Finset I} {swap : X → X}

noncomputable def mergeBy (g : V → V → Prop) (tag : Edge V → I)
    (r : X → Finset I) (p : X → Prop) (e f : Edge V) :=
  e = f ∨ (Live g e ∧ Live g f ∧ Together r p (tag e) (tag f))

omit [Fintype X] [Fintype I] in
theorem Packets.realize (h : Packets g tag r swap m) {p : X → Prop}
    (choice : ∀ x, p x ↔ ¬p (swap x)) (thin : Sparse r p) :
    Layout g (mergeBy g tag r p) := by
  refine ⟨⟨fun _ => .inl rfl,?_,?_⟩,?_,?_⟩
  · rintro a b (e|⟨l,j,t⟩)
    · exact .inl e.symm
    exact .inr ⟨j,l,t.sym⟩
  · rintro a b c (rfl|⟨l,j,t⟩) k
    · exact k
    rcases k with rfl|⟨_,b,z⟩
    · exact .inr ⟨l,j,t⟩
    exact .inr ⟨l,b,Together.trans thin t z⟩
  · intro a b k ne
    obtain ⟨l,j,t⟩ := k.resolve_left ne
    refine ⟨l,?_⟩
    by_contra nd
    rcases t with e|⟨x,y,i,w,c,d,o⟩
    · exact h.proper _ _ l j ne nd e
    have eq := h.compatible l j ne nd _ _ c d o
    exact (choice _).mp i (eq ▸ w)
  intro a b c d t
  have ac (u : Together r p (tag {a,b}) (tag {c,d})) :
      mergeBy g tag r p {a,b} {c,d} :=
    .inr ⟨⟨_,_,t.a,rfl⟩,⟨_,_,t.c,rfl⟩,u⟩
  have bd (u : Together r p (tag {b,c}) (tag {d,a})) :
      mergeBy g tag r p {b,c} {d,a} :=
    .inr ⟨⟨_,_,t.b,rfl⟩,⟨_,_,t.d,rfl⟩,u⟩
  rcases h.demand t with e|e|⟨x,u,v,i,j⟩
  · exact .inl (ac (.inl e))
  · exact .inr (bd (.inl e))
  by_cases z : p (swap x)
  · exact .inr (bd (Step.join ⟨_,z,i,j⟩))
  exact .inl (ac (Step.join ⟨_,(choice _).mpr z,u,v⟩))

/-- The recovered solution keeps all pre-grouped equalities, and every
actual monochromatic track in this solution is bounded as well. -/
theorem Packets.solve (h : Packets g tag r swap m) :
    ∃ R, Layout g R ∧ (∀ e f, Live g e → Live g f → tag e = tag f → R e f) ∧
      ∀ e, Live g e → (cell R e).card ≤ 3*m := by
  classical
  obtain ⟨p,c,k⟩ := pick r h.size h.thin swap h.rev h.diff
  refine ⟨_,h.realize c k,fun _ _ a b eq => .inr ⟨a,b,.inl eq⟩,?_⟩
  intro e l
  obtain ⟨_,_,size,_⟩ := centre k h.size (tag e)
  have sub : cell (mergeBy g tag r p) e ⊆ (bag r p (tag e)).biUnion (fibre g tag) := by
    intro f i
    have a : Live g f := (h.realize c k).live l i
    have t : Together r p (tag e) (tag f) := by
      rcases cell_mem.mp i with rfl|b
      · exact .inl rfl
      exact b.2.2
    exact mem_biUnion.mpr ⟨_,inside.mpr t,mem_filter.mpr ⟨ed.mpr a,rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ m (fun i _ =>
    h.bound i)).trans (Nat.mul_le_mul_right m size))

theorem Packets.palette (h : Packets g tag r swap m) (s : Simple g) (d : AtMost g 4) :
    Free g (3*m*6+1) := by
  obtain ⟨_,a,_,b⟩ := h.solve
  exact a.compress s d b

end Exchange
end Quartic

