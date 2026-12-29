import Quartic.Base

/- The interface consists of a two-colour port at each end and the neighbouring
three-colour sets. Consecutive two-sets must intersect in exactly one colour.
Each new third colour must avoid both neighbouring palettes. -/
namespace Quartic.Corridor
open Finset
variable {q : ℕ}
abbrev Sw (q : ℕ) := Finset (Fin q)
def Meet (x y : Sw q) := ∃ a, a ∈ x ∧ a ∈ y
def Link (x y : Sw q) := x.card = 2 ∧ y.card = 2 ∧ x ≠ y ∧ Meet x y

inductive Run : ℕ → Sw q → Sw q → Prop
  | base {x : Sw q} (size : x.card = 2) : Run 0 x x
  | next {n : ℕ} {x y z : Sw q} (e : Link x y) (t : Run n y z) : Run (n+1) x z

/-- Three-colour palettes are obtained by adjoining w to each port.
The previously assigned triple becomes the next left boundary. -/
inductive Filled : ℕ → Sw q → Sw q → Sw q → Sw q → Prop
  | base {l x r : Sw q} (size : x.card = 2) (w : Fin q)
      (ok : w ∉ x ∪ l ∪ r) : Filled 0 l x x r
  | next {n : ℕ} {l x y z r : Sw q} (e : Link x y) (w : Fin q)
      (ok : w ∉ x ∪ l ∪ y) (t : Filled n (insert w x) y z r) : Filled (n+1) l x z r

variable {x y z l r : Sw q}

theorem joinBound (a : Meet x y) : (x ∪ y).card + 1 ≤ x.card + y.card := by
  obtain ⟨i,j,k⟩ := a
  have p : 0 < (x ∩ y).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨j,k⟩⟩
  have := card_union_add_card_inter x y
  omega

theorem reserve (b : 7 ≤ q) (m : x.card = 2) (i : l.card ≤ 3) (j : r.card ≤ 3)
    (a : Meet x l) (c : Meet x r) : ∃ w, w ∉ x ∪ l ∪ r := by
  have u := joinBound a
  obtain ⟨d,e,f⟩ := c
  have v := joinBound (x := x ∪ l) (y := r) ⟨d,mem_union_left _ e,f⟩
  obtain ⟨w,_,o⟩ := not_subset.mp (show ¬univ ⊆ x ∪ l ∪ r from by
    intro k
    have := card_le_card k
    rw [card_univ,Fintype.card_fin] at this
    omega)
  exact ⟨w,o⟩

theorem outside (b : 7 ≤ q) (a : x.card = 2) (c : z.card = 2) :
    ∃ w, w ∉ x ∧ w ∉ z := by
  obtain ⟨w,_,o⟩ := not_subset.mp (show ¬univ ⊆ x ∪ z from by
    intro k
    have h := card_le_card k
    have := card_union_le x z
    rw [card_univ,Fintype.card_fin] at h
    omega)
  exact ⟨w,fun e => o (mem_union_left _ e),fun e => o (mem_union_right _ e)⟩

theorem middle (b : 7 ≤ q) (i : x.card = 2) (j : z.card = 2) :
    ∃ y, Link x y ∧ Link y z := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < x.card by omega)
  obtain ⟨c,k⟩ := card_pos.mp (show 0 < z.card by omega)
  by_cases e : Meet x z
  · obtain ⟨t,l,m⟩ := e
    obtain ⟨u,n,o⟩ := outside b i j
    have d : ({u,t} : Sw q).card = 2 := card_pair (fun e => n (e.symm ▸ l))
    exact ⟨_,⟨i,d,fun e => n (e.symm ▸ mem_insert_self _ _),t,l,by simp⟩,
      d,j,fun e => o (e ▸ mem_insert_self _ _),t,by simp,m⟩
  have u : c ∉ x := fun w => e ⟨c,w,k⟩
  have v : a ∉ z := fun w => e ⟨a,h,w⟩
  have d : ({a,c} : Sw q).card = 2 := card_pair (fun t => v (t.symm ▸ k))
  refine ⟨_,⟨i,d,?_,a,h,by simp⟩,d,j,?_,c,by simp,k⟩
  · intro t; apply u; rw [t]; simp
  intro t; apply v; rw [←t]; simp

theorem anyRun (b : 7 ≤ q) (i : x.card = 2) (j : z.card = 2) (d : ℕ) :
    Run (d+2) x z := by
  induction d generalizing x with
  | zero =>
    obtain ⟨y,f,g⟩ := middle b i j
    exact .next f (.next g (.base j))
  | succ d ih =>
    obtain ⟨y,f,_⟩ := middle b i j
    exact .next f (ih f.2.1)

theorem fill {n : ℕ} (b : 7 ≤ q) (t : Run n x z)
    (i : l.card ≤ 3) (j : r.card ≤ 3) (a : Meet x l) (c : Meet z r) :
    Filled n l x z r := by
  induction t generalizing l with
  | base d =>
    obtain ⟨w,k⟩ := reserve b d i j a c
    exact .base d w k
  | @next n x y z e t ih =>
    obtain ⟨w,k⟩ := reserve b e.1 i (show y.card ≤ 3 by rw [e.2.1]; decide) a e.2.2.2
    obtain ⟨d,h,v⟩ := e.2.2.2
    refine .next e w k (ih ?_ ⟨d,v,mem_insert_of_mem h⟩ c)
    have := card_insert_le w x
    have := e.1
    omega

theorem bridge (b : 7 ≤ q) (i : x.card = 2) (j : z.card = 2)
    (left : l.card ≤ 3) (right : r.card ≤ 3) (a : Meet x l) (c : Meet z r) (d : ℕ) :
    Filled (d+2) l x z r := fill b (anyRun b i j d) left right a c

end Quartic.Corridor
