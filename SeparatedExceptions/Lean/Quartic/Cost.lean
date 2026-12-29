import Quartic.Repair
namespace Quartic
open Finset Growth
namespace Exchange

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {R T : Edge V → Edge V → Prop} {e f : Edge V} {X : Part V} {b : ℕ}

/-- Only requests between different old classes cost anything. -/
def charged (g : V → V → Prop) (R : Edge V → Edge V → Prop) (X : Part V)
    (e : Edge V) := ∃ f, Demand g R X e f ∧ ¬R e f

/-- A matching partition repeating both pairs on every square. -/
def Parallel (g : V → V → Prop) (T : Edge V → Edge V → Prop) :=
  Layout g T ∧ ∀ ⦃x y z t⦄, Quad g x y z t → T {x,y} {z,t}

theorem bounded_close (a : Equivalence T) (p : ∀ ⦃u v⦄, R u v → T u v)
    (d : ∀ ⦃u v⦄, Demand g R X u v → T u v) (h : close g R X e f) :
    T e f :=
  h (T e) (a.refl e) fun {_ _} m k => a.trans k (m.elim (fun t => p t) (fun t => d t))

theorem Parallel.clean (a : Parallel g T) (p : ∀ ⦃u v⦄, R u v → T u v) :
    ¬Clash (close g R X) := by
  rintro ⟨i,j,h,ne,nd⟩
  have d : ∀ ⦃u v⦄, Demand g R X u v → T u v := by
    rintro _ _ ⟨x,y,z,t,k,_,rfl,rfl⟩
    exact a.2 k.rot
  exact nd (a.1.sep (bounded_close a.1.eqv p d h) ne).2

variable [Fintype V]

theorem Best.refines (a : Best g R) (t : Parallel g T) : ∀ ⦃u v⦄, R u v → T u v := by
  intro u v h
  have w : Reach (Hop g (cell R)) u v := by rw [a.real]; exact h
  apply w (T u) (t.1.eqv.refl _)
  rintro _ _ ⟨_,x,y,z,l,k,rfl,rfl⟩ p
  exact t.1.eqv.trans p (t.2 k)

theorem charged_rim (s : Simple g) (a : charged g R {e} f) : f ∈ rim g e := by
  obtain ⟨l,⟨x,y,z,t,p,⟨_,cut⟩,rfl,rfl⟩,_⟩ := a
  rw [mem_singleton,mem_singleton] at cut
  by_cases h : ({x,y} : Edge V) = e
  · subst e
    exact rim_mem.mpr ⟨⟨_,_,p.b,rfl⟩,(diff_edges s p.a p.e).symm,
      not_disjoint_iff.mpr ⟨y,by simp,by simp⟩⟩
  have k : ({z,t} : Edge V) = e := Classical.byContradiction fun n =>
    cut (iff_of_false h n)
  subst e
  exact rim_mem.mpr ⟨⟨_,_,p.b,rfl⟩,diff_edges s p.b p.f,
    not_disjoint_iff.mpr ⟨z,by simp,by simp⟩⟩

noncomputable def pool (g : V → V → Prop) (R : Edge V → Edge V → Prop) (X : Part V) :
    Part V := by
  classical exact (univ.filter (charged g R X)).biUnion (cell R)

theorem changed (a : Equivalence R) (k : close g R X e f) (n : ¬ R e f) :
    e ∈ pool g R X := by
  classical
  by_contra out
  apply n
  apply k (R e) (a.refl _)
  intro u v h i
  by_cases r : R u v
  · exact a.trans i r
  apply False.elim
  apply out
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,v,h.resolve_left r,r⟩,
    cell_mem.mpr (a.symm i)⟩

theorem all_cost (a : Equivalence R) (g : V → V → Prop) (X : Part V) :
    (pairs (close g R X) \ pairs R).card ≤ (pool g R X).card * (pool g R X).card := by
  classical
  rw [← card_product]
  apply card_le_card
  intro z m
  obtain ⟨i,n⟩ := mem_sdiff.mp m
  have h := recorded.mp i
  have d := fun r => n (recorded.mpr r)
  exact mem_product.mpr ⟨changed a h d,changed a ((close_equiv a g X).symm h)
    (fun t => d (a.symm t))⟩

theorem few (s : Simple g) (d : AtMost g 4) (i : Live g e)
    (small : ∀ f, charged g R {e} f → (cell R f).card ≤ b) :
    (pool g R {e}).card ≤ 6*b := by
  classical
  let S := univ.filter (charged g R {e})
  have sub : S ⊆ rim g e := fun _ m => charged_rim s (mem_filter.mp m).2
  have bound : S.card ≤ 6 := (card_le_card sub).trans (rim_size s d i)
  exact (card_biUnion_le_card_mul S (cell R) b fun _ m =>
    small _ (mem_filter.mp m).2).trans (Nat.mul_le_mul_right _ bound)

/-- A large minimum part needs a clash or a large transverse part
at every one of its edges, through an actually unequal rail pair. -/
theorem transverse (s : Simple g) (d : AtMost g 4) (a : Best g R) (i : Live g e)
    (big : (6*b)*(6*b) < 2*((cell R e).card-1)) :
    Clash (close g R {e}) ∨ ∃ f, charged g R {e} f ∧ b < (cell R f).card := by
  classical
  rcases cut_law (e := e) (X := {e}) s a (singleton_subset_iff.mpr
    (cell_mem.mpr (a.1.eqv.refl _))) with h|h
  · exact .inl h
  right
  by_contra no
  have t := few (R := R) (b := b) s d i (fun f u =>
    le_of_not_gt fun k => no ⟨f,u,k⟩)
  rw [card_singleton,one_mul] at h
  exact (not_le_of_gt big)
    (h.trans ((all_cost a.1.eqv g {e}).trans (Nat.mul_le_mul t t)))

theorem parallel_cut (s : Simple g) (a : Best g R) (t : Parallel g T)
    (i : X ⊆ cell R e) :
    2 * (X.card * ((cell R e).card - X.card)) ≤ (pairs (close g R X) \ pairs R).card :=
  (cut_law s a i).resolve_left (t.clean (a.refines t))

end Exchange
end Quartic

