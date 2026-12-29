import Quartic.Main

namespace Quartic
open Finset

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {T S W : Finset V} {x y z t : V} {q : ℕ}

omit [DecidableEq V] in
theorem deg_sub (a : T ⊆ S) (g : V → V → Prop) (x : V) :
    localDeg g T x ≤ localDeg g S x := by
  classical
  exact card_le_card (filter_subset_filter _ a)

omit [DecidableEq V] in
theorem deg_small (d : AtMost g 4) (S : Finset V) (x : V) : localDeg g S x ≤ 4 := by
  classical exact d x _ (fun _ h => (mem_filter.mp h).2)

omit [DecidableEq V] in
theorem vol_sub (g : V → V → Prop) (a : T ⊆ S) : volume g T ≤ volume g S := by
  apply le_trans (sum_le_sum (s := T) (f := localDeg g T) (g := localDeg g S)
    fun x _ => deg_sub a g x)
  exact sum_le_sum_of_subset a

variable [Fintype V]

/-- Closed one-neighbourhood. -/
noncomputable def hood (g : V → V → Prop) (T : Finset V) := T ∪ T.biUnion (nbr g)

theorem seed_in (g : V → V → Prop) (T : Finset V) : T ⊆ hood g T :=
  subset_union_left

theorem next_in (hx : x ∈ T) (a : g x y) : y ∈ hood g T :=
  mem_union_right _ (mem_biUnion.mpr ⟨_,hx,adj.mpr a⟩)

theorem hood_size (d : AtMost g 4) (T : Finset V) : (hood g T).card ≤ 5*T.card := by
  have b := card_biUnion_le_card_mul T (nbr g) 4 (fun x _ =>
    d x _ fun _ h => adj.mp h)
  have z := card_union_le T (T.biUnion (nbr g))
  unfold hood
  omega

def Residue (g : V → V → Prop) (T S : Finset V) (x y : V) :=
  x ∈ T ∧ y ∉ S ∧ g x y

noncomputable def crossSet (g : V → V → Prop) (T S : Finset V) : Finset (Edge V) := by
  classical exact univ.filter fun e => ∃ u v, Residue g T S u v ∧ e = {u,v}

theorem cross_mem {e : Edge V} :
    e ∈ crossSet g T S ↔ ∃ u v, Residue g T S u v ∧ e = {u,v} := by
  classical simp [crossSet]

omit [Fintype V] in
theorem one_inside (a : localDeg g S x ≤ 1) (b : y ∈ S) (c : z ∈ S)
    (e : g x y) (f : g x z) : y = z := by
  by_contra ne
  have := two_neighbours b c e f ne
  omega

/-- A residual cut closes under every square, even if its other two
vertices were not initially required to belong to the seed. -/
theorem residual_cut (s : Simple g) (d : AtMost g 4) (a : T ⊆ S)
    (hi : ∀ ⦃u v⦄, Residue g T S u v → 3 ≤ localDeg g T u)
    (lo : ∀ ⦃v⦄, v ∈ hood g T → v ∉ S → localDeg g S v ≤ 1) :
    Bundle g (crossSet g T S) := by
  have inner {u v} (r : Residue g T S u v) : v ∉ T := fun h => r.2.1 (a h)
  have outer {u v} (r : Residue g T S u v) := lo (next_in r.1 r.2.2) r.2.1
  have opp {u v w p} (r : Residue g T S u v) (k : Quad g u v w p) :
      Residue g T S p w := by
    have ip := full_neighbours d (hi r) k.a (s.2 _ _ k.d) (inner r) k.f
    exact ⟨ip,fun h => k.e (one_inside (outer r) (a r.1) h (s.2 _ _ k.a) k.b),
      s.2 _ _ k.c⟩
  refine ⟨?_,?_,?_⟩
  · intro e m
    obtain ⟨u,v,h,rfl⟩ := cross_mem.mp m
    exact ⟨u,v,h.2.2,rfl⟩
  · intro e he f hf ne
    obtain ⟨u,v,r,rfl⟩ := cross_mem.mp he
    obtain ⟨w,p,j,rfl⟩ := cross_mem.mp hf
    rw [disjoint_left]
    intro z mz nz
    simp only [mem_insert,mem_singleton] at mz nz
    rcases mz with rfl|rfl <;> rcases nz with eq|eq <;> subst_vars
    · exact inner j (full_neighbours d (hi r) r.2.2 j.2.2 (inner r)
        (fun e => ne (by rw [e])))
    · exact inner j r.1
    · exact inner r j.1
    · have e := one_inside (outer r) (a r.1) (a j.1) (s.2 _ _ r.2.2) (s.2 _ _ j.2.2)
      exact ne (by rw [e])
  intro u v w p k m
  obtain ⟨i,j,r,e⟩ := cross_mem.mp m
  have m1 : u ∈ ({i,j} : Edge V) := e ▸ mem_insert_self _ _
  have m2 : v ∈ ({i,j} : Edge V) := e ▸ (by simp : v ∈ ({u,v} : Edge V))
  rw [mem_insert,mem_singleton] at m1 m2
  rcases m1 with rfl|rfl <;> rcases m2 with rfl|rfl
  · exact (s.1 _ k.a).elim
  · exact cross_mem.mpr ⟨_,_,opp r k,pair_comm _ _⟩
  · exact cross_mem.mpr ⟨_,_,opp r (k.rev s),rfl⟩
  exact (s.1 _ k.a).elim

theorem cover_hood (u : Critical g q) (hq : 6*T.card < q) (a : T ⊆ S)
    (hi : ∀ ⦃x y⦄, Residue g T S x y → 3 ≤ localDeg g T x)
    (lo : ∀ ⦃y⦄, y ∈ hood g T → y ∉ S → localDeg g S y ≤ 1) :
    hood g T ⊆ S := by
  have b := residual_cut u.1 u.2.1 a hi lo
  have sz : (crossSet g T S).card ≤ T.card := by
    apply hit_bound b.matching
    intro e m
    obtain ⟨x,y,r,rfl⟩ := cross_mem.mp m
    exact ⟨x,r.1,by simp⟩
  have peel := bundle_peel (q := q) u.1 u.2.1 b (by omega)
  intro y h
  rcases mem_union.mp h with i|i
  · exact a i
  obtain ⟨x,m,e⟩ := mem_biUnion.mp i
  by_contra out
  have j := adj.mp e
  have k := u.2.2.2.2 _ peel.base peel.sub ⟨x,y,j,
    fun f => f.2 (cross_mem.mpr ⟨x,y,⟨m,out,j⟩,rfl⟩)⟩
  exact u.2.2.2.1 ((peel_iff u.1 peel (by omega)).mpr k)

end Quartic

