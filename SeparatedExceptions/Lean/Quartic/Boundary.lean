import Quartic.Collision
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {d : ℕ} {p : Link g → Prop} {x y : V}

noncomputable def nbr (g : V → V → Prop) (x : V) : Finset V := by
  classical exact univ.filter (g x)

omit [DecidableEq V] in
theorem adj {x y : V} : y ∈ nbr g x ↔ g x y := by
  classical simp [nbr]

noncomputable def rim (g : V → V → Prop) (e : Edge V) : Finset (Edge V) := by
  classical exact univ.filter (fun f => Live g f ∧ f ≠ e ∧ ¬ Disjoint e f)

theorem rim_mem {e f : Edge V} :
    f ∈ rim g e ↔ Live g f ∧ f ≠ e ∧ ¬ Disjoint e f := by
  classical simp [rim]

omit [Fintype V] in
private theorem row (h : Simple g) {x : V} {b : Edge V} (l : Live g b)
    (i : x ∈ b) : ∃ y, g x y ∧ b = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := l
  rw [mem_insert,mem_singleton] at i
  rcases i with rfl|rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,h.2 _ _ hab,pair_comm _ _⟩

omit [Fintype V] in
private theorem trim_count {T : Finset V} {x : V} (m : x ∈ T) {k} (b : T.card ≤ k) :
    (T.erase x).card ≤ k - 1 := by rw [card_erase_of_mem m]; omega

private theorem both (h : Simple g) {F : Finset (Edge V)} {U W : Finset V} {k : ℕ}
    (s : F ⊆ rim g {x,y}) (b : U.card ≤ k) (c : W.card ≤ k)
    (u : ∀ z, g x z → ({x,z} : Edge V) ∈ F → z ∈ U)
    (w : ∀ z, g y z → ({y,z} : Edge V) ∈ F → z ∈ W) : F.card ≤ 2*k := by
  let A := U.image (fun z => ({x,z} : Edge V))
  let B := W.image (fun z => ({y,z} : Edge V))
  have sub : F ⊆ A ∪ B := by
    intro f hf
    obtain ⟨l,_,i⟩ := rim_mem.mp (s hf)
    obtain ⟨v,iv,jv⟩ := not_disjoint_iff.mp i
    rw [mem_insert,mem_singleton] at iv
    rcases iv with rfl|rfl
    · obtain ⟨z,e,rfl⟩ := row h l jv
      exact mem_union_left _ (mem_image.mpr ⟨z,u z e hf,rfl⟩)
    · obtain ⟨z,e,rfl⟩ := row h l jv
      exact mem_union_right _ (mem_image.mpr ⟨z,w z e hf,rfl⟩)
  have ca : A.card ≤ k := card_image_le.trans b
  have cb : B.card ≤ k := card_image_le.trans c
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem rim_size (h : Simple g) (deg : AtMost g d) {e} (l : Live g e) :
    (rim g e).card ≤ 2 * (d-1) := by
  obtain ⟨x,y,xy,rfl⟩ := l
  have le (z) := deg z (nbr g z) (fun _ hy => adj.mp hy)
  apply both h (x := x) (y := y) (Subset.refl _)
    (trim_count (adj.mpr xy) (le x)) (trim_count (adj.mpr (h.2 _ _ xy)) (le y))
  · intro z a b
    exact mem_erase.mpr ⟨fun eq => (rim_mem.mp b).2.1 (by rw [eq]),adj.mpr a⟩
  · intro z a b
    exact mem_erase.mpr ⟨fun eq => (rim_mem.mp b).2.1 (by rw [eq,pair_comm]),adj.mpr a⟩

private theorem rail_missing (h : Simple g) {x y w z} (s : Quad g x y z w) :
    ({w,x} : Edge V) ∈ rim g {x,y} := by
  refine rim_mem.mpr ⟨⟨_,_,s.d,rfl⟩,?_,not_disjoint_iff.mpr ⟨x,by simp,by simp⟩⟩
  intro eq
  have u : y ∈ ({w,x} : Edge V) := eq.symm ▸ (by simp : y ∈ ({x,y} : Edge V))
  rw [mem_insert,mem_singleton] at u
  exact u.elim s.f (sep h s.a).symm

theorem extra_size (h : Simple g) (deg : AtMost g d) {a b}
    (t : Step side p a b) (ne : b ≠ a) :
    ((rim g b) \ (rim g a)).card ≤ 2 * (d-2) := by
  obtain ⟨x,y,_,rfl⟩ := live_side t.choose_spec.2.1
  obtain ⟨z,w,s,_,rfl⟩ := from_edge h t ne
  have le (u) := deg u (nbr g u) (fun _ hy => adj.mp hy)
  have ly := trim_count (mem_erase.mpr ⟨s.f,adj.mpr (h.2 _ _ s.b)⟩)
    (trim_count (adj.mpr s.c) (le z))
  have lx := trim_count (mem_erase.mpr ⟨s.e,adj.mpr s.d⟩)
    (trim_count (adj.mpr (h.2 _ _ s.c)) (le w))
  apply both h (x := z) (y := w) sdiff_subset ly lx
  · intro u e f
    obtain ⟨i,j⟩ := mem_sdiff.mp f
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun eq => (rim_mem.mp i).2.1 (by rw [eq]),adj.mpr e⟩⟩
    intro eq
    subst u
    apply j
    rw [pair_comm x y]
    exact rail_missing h (s.rev h)
  · intro u e f
    obtain ⟨i,j⟩ := mem_sdiff.mp f
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun eq =>
      (rim_mem.mp i).2.1 (by rw [eq,pair_comm]),adj.mpr e⟩⟩
    intro eq
    subst u
    exact j (rail_missing h s)

noncomputable def limit (d : ℕ) := 2*(d-1) + 4*(d-2) + 1

theorem frontier (h : Simple g) (deg : AtMost g d) (c : Choice g p)
    {e} (l : Live g e) :
    ((bag side p e).biUnion (rim g)).card < limit d := by
  let B := bag side p e
  obtain ⟨a,ha,sz,prop⟩ := centre c.2 (width h) e
  have la : Live g a := by
    rcases inside.mp ha with eq|⟨_,_,_,_,_,f,_⟩
    · exact eq ▸ l
    · exact live_side f
  let D := fun b => rim g b \ rim g a
  have ex : ((B.erase a).biUnion D).card ≤ (B.erase a).card * (2*(d-2)) := by
    apply card_biUnion_le_card_mul
    intro b hb
    obtain ⟨ne,m⟩ := mem_erase.mp hb
    exact extra_size h deg (prop b m ne) ne
  have small : (B.erase a).card ≤ 2 := trim_count ha sz
  have sub : B.biUnion (rim g) ⊆ rim g a ∪ (B.erase a).biUnion D := by
    intro f hf
    obtain ⟨b,hb,k⟩ := mem_biUnion.mp hf
    by_cases m : f ∈ rim g a
    · exact mem_union_left _ m
    have ne : b ≠ a := fun e => m (e ▸ k)
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne,hb⟩,mem_sdiff.mpr ⟨k,m⟩⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  have j := ex.trans (Nat.mul_le_mul_right _ small)
  have k := rim_size h deg la
  change (B.biUnion (rim g)).card < _
  unfold limit
  omega

end Quartic
