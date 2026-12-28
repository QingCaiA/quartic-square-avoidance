import Quartic.Pressure

namespace Quartic
open Finset Growth

variable {V C : Type} [DecidableEq V] [Fintype V] {r g : V → V → Prop}
  {F : Edge V → C} {A : Finset (Part V)} {q k w : ℕ}

/-- A simultaneous obstruction. The members are edge-disjoint matchings,
not necessarily vertex-disjoint. Each edge is a possible last rung. -/
structure Family (g : V → V → Prop) (k q : ℕ) (A : Finset (Part V)) : Prop where
  hard : Tight support A q
  count : q < A.card
  live : ∀ M ∈ A, ∀ e ∈ M, Live g e
  matching : ∀ M ∈ A, Matching M
  apart : ∀ M ∈ A, ∀ N ∈ A, M ≠ N → Disjoint M N
  size : ∀ M ∈ A, q ≤ M.card*6
  connected : ∀ M ∈ A, Joined g (support M)
  ends : ∀ M ∈ A, ∀ e ∈ M, ∃ L : Strip g (4*k+1), LocalWitness k L ∧
    ({L.v (4*k+1 : ℕ) false,L.v (4*k+1 : ℕ) true} : Edge V) = e ∧
    ∀ j : ℤ, 0 ≤ j → j ≤ ↑(4*k+1 : ℕ) → ({L.v j false,L.v j true} : Edge V) ∈ M

/-- Any encoded successful colouring of any such critical subgraph
contains a tight subfamily with all the stated properties. -/
theorem in_every_colouring (u : Critical r q) (sub : Below r g)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q)
    (p : DistinctAt r F) (t : Safe r (fun x y => F {x,y})) :
    ∃ A ⊆ parts r F, Family g k q A := by
  have no : ¬Paint support (parts r F) q :=
    fun j => u.2.2.2.1 (paint_parts u.1 p t j)
  obtain ⟨A,m,a⟩ := trim no
  have pos : 0 < q := by have := palette_room hk; omega
  have size := fun M (i : M ∈ A) => forced_size u.1 u.2.1 m a i
  refine ⟨A,m,a,a.many pos,?_,fun _ j => part_match p (m j),
    fun _ i _ j => part_disjoint (m i) (m j),size,
    fun _ i => support_joined u.1 sub (m i),?_⟩
  · intro M i e j
    obtain ⟨x,y,h,rfl⟩ := (part_on (m i) j).1
    exact ⟨_,_,sub h,rfl⟩
  intro M i e j
  have big : cap 3 (4*k) < M.card := by
    unfold palette at hq
    have := size M i
    omega
  obtain ⟨L,eq,all⟩ := part_end u.1 u.2.1 p (m i) big j
  exact ⟨_,witness_up sub u hk hq L,eq,all⟩

theorem encoded_family (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q) (no : ¬Free g q) :
    ∃ (r : V → V → Prop) (D : Type) (f : Edge V → D), Below r g ∧ Critical r q ∧
      ∃ A ⊆ parts r f, Family g k q A := by
  obtain ⟨r,sub,u⟩ := extract s d av no
  rcases isEmpty_or_nonempty V with v|v
  · exact False.elim (no ⟨fun x _ => isEmptyElim x,⟨fun {x _} => isEmptyElim x,
      fun {x _ _} => isEmptyElim x⟩,fun {x _ _ _} => isEmptyElim x⟩)
  obtain ⟨x⟩ := v
  obtain ⟨D,c,p,t⟩ := u.2.2.1
  letI : Nonempty D := ⟨c x x⟩
  obtain ⟨f,e,j⟩ := encode u.1 p
  have b : Safe r (fun x y => f {x,y}) := by
    intro a b d h i l o v w z
    change f {a,b} = f {d,h} ∨ f {b,d} = f {h,a}
    rw [e _ _ i,e _ _ l,e _ _ o,e _ _ v]
    exact t i l o v w z
  exact ⟨r,D,f,sub,u,in_every_colouring u sub hk hq j b⟩

theorem family_exists (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q) (no : ¬Free g q) :
    ∃ A, Family g k q A := by
  obtain ⟨_,_,_,_,_,A,_,h⟩ := encoded_family s d av hk hq no
  exact ⟨A,h⟩

theorem Family.tips (a : Family g k q A) : ∀ M ∈ A, ∀ x ∈ support M, Tip g k x := by
  intro M i x h
  obtain ⟨e,j,t⟩ := in_support.mp h
  obtain ⟨L,l,eq,_⟩ := a.ends M i e j
  exact ⟨L,l,eq.symm ▸ t⟩

theorem Family.degree (a : Family g k q A) (M : Part V) (i : M ∈ A) :
    ∃ D ⊆ A, q ≤ D.card ∧ ∀ N ∈ D, M ≠ N ∧ Over support M N := by
  classical
  let D := A.filter (fun N => M ≠ N ∧ Over support M N)
  exact ⟨D,filter_subset _ _,a.hard.pressure i D
    (fun _ h ne o => mem_filter.mpr ⟨h,ne,o⟩),fun _ h => (mem_filter.mp h).2⟩

end Quartic

