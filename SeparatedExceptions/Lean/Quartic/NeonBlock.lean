import Quartic.Base

/-! Two rows of three common neighbours. No host restrictions except simplicity. -/
namespace Quartic.Neon
open Finset
variable {V C : Type} {g : V → V → Prop} {c : V → V → C}
  {a b : Fin 3 → V} {x y z p : V}

theorem copyEntry (s : Simple g) (h : Proper g c) (t : Safe g c)
    (ne : x ≠ y) (hb : Function.Injective b) (m : ∀ i, g x (b i))
    (n : ∀ i, g y (b i)) (i : Fin 3) :
    ∃ j, j ≠ i ∧ c y (b i) = c x (b j) := by
  have choose : ∀ l : Fin 3, ∃ j k, l ≠ j ∧ l ≠ k ∧ j ≠ k := by decide
  obtain ⟨j,k,ij,ik,jk⟩ := choose i
  have pair (l) (u : i ≠ l) : c x (b i) = c y (b l) ∨ c y (b i) = c x (b l) := by
    rcases t (m i) (s.2 _ _ (n i)) (n l) (s.2 _ _ (m l)) ne (fun e => u (hb e)) with e|e
    · exact .inl e
    exact .inr ((h.sym (n i)).trans (e.trans (h.sym (s.2 _ _ (m l)))))
  rcases pair j ij with ej|ej
  · rcases pair k ik with ek|ek
    · exact (jk (hb (h.inj (n j) (n k) (ej.symm.trans ek)))).elim
    exact ⟨_,ik.symm,ek⟩
  exact ⟨_,ij.symm,ej⟩

/-- The two ordered triples name the rows and columns of a complete 3 by 3 array. -/
structure Grid (g : V → V → Prop) (a b : Fin 3 → V) : Prop where
  left : Function.Injective a
  right : Function.Injective b
  cross : ∀ i j, g (a i) (b j)

noncomputable def vec (x y z : V) (i : Fin 3) : V :=
  if i = 0 then x else if i = 1 then y else z

/-- In any proper safe colouring the row and column images are one set. -/
theorem palette [DecidableEq C] (s : Simple g) (h : Proper g c) (t : Safe g c)
    (w : Grid g a b) :
    ∃ S : Finset C, S.card = 3 ∧
      (∀ i, univ.image (fun j => c (a i) (b j)) = S) ∧
      (∀ j, univ.image (fun i => c (b j) (a i)) = S) := by
  let S := univ.image (fun j => c (a 0) (b j))
  have rowCard (i) : (univ.image fun j => c (a i) (b j)).card = 3 := by
    rw [card_image_of_injective _ (fun _ _ e => w.right (h.inj (w.cross i _) (w.cross i _) e)),
      card_univ,Fintype.card_fin]
  have size : S.card = 3 := rowCard 0
  have rows (i) : univ.image (fun j => c (a i) (b j)) = S := by
    by_cases e : 0 = i
    · subst i; rfl
    apply eq_of_subset_of_card_le _ (size.trans (rowCard i).symm).le
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    obtain ⟨l,_,hl⟩ := copyEntry s h t (fun m => e (w.left m)) w.right
      (w.cross 0) (w.cross i) j
    exact mem_image.mpr ⟨l,mem_univ _,hl.symm⟩
  refine ⟨S,size,rows,?_⟩
  intro j
  have colCard : (univ.image fun i => c (b j) (a i)).card = 3 := by
    have n (i) := s.2 _ _ (w.cross i j)
    rw [card_image_of_injective _ (fun _ _ e => w.left (h.inj (n _) (n _) e)),
      card_univ,Fintype.card_fin]
  apply eq_of_subset_of_card_le _ (size.trans colCard.symm).le
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  rw [← h.sym (w.cross i j),← rows i]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

/-- Two edges from p use up the entire complement of the block palette. -/
theorem reserve {f : V → V → Fin 5} (s : Simple g) (h : Proper g f) (t : Safe g f)
    (w : Grid g a b) :
    ∃ F : Finset (Fin 5), F.card = 2 ∧
      (∀ i z, g (a i) z → (∀ j, z ≠ b j) → f (a i) z ∈ F) ∧
      (∀ z i j, g z (a i) → g z (b j) → (∀ k, z ≠ a k) → (∀ k, z ≠ b k) →
        F = {f z (a i), f z (b j)}) := by
  obtain ⟨S,r,l,m⟩ := palette s h t w
  let F := univ \ S
  have sz : F.card = 2 := by
    unfold F
    rw [card_sdiff (subset_univ _),r,card_univ,Fintype.card_fin]
  have ext (i z) (v : g (a i) z) (k : ∀ j, z ≠ b j) : f (a i) z ∈ F := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [← l i]
    intro u
    obtain ⟨j,_,e⟩ := mem_image.mp u
    exact k j (h.inj v (w.cross i j) e.symm)
  refine ⟨F,sz,ext,?_⟩
  intro z i j u v ra rb
  have ne : f z (a i) ≠ f z (b j) := by
    intro e
    have eq := h.inj u v e
    exact s.1 (b j) (eq ▸ w.cross i j)
  symm
  apply eq_of_subset_of_card_le _ (sz.trans (card_pair ne).symm).le
  apply insert_subset
  · rw [h.sym u]
    exact ext _ _ (s.2 _ _ u) rb
  apply singleton_subset_iff.mpr
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rw [← m j,h.sym v]
  intro hk
  obtain ⟨i,_,e⟩ := mem_image.mp hk
  exact ra i (h.inj (s.2 _ _ v) (s.2 _ _ (w.cross i j)) e.symm)

theorem apart {f : V → V → C} [DecidableEq C] (h : Proper g f)
    {a₁ b₁ a₂ b₂ : V} (u : g p a₁) (v : g p b₁) (w : g p a₂) (z : g p b₂)
    (ne : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) :
    Disjoint ({f p a₁,f p b₁} : Finset C) {f p a₂,f p b₂} := by
  apply disjoint_left.mpr
  intro k m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl <;> rcases n with e|e
  · exact ne.1 (h.inj u w e)
  · exact ne.2.1 (h.inj u z e)
  · exact ne.2.2.1 (h.inj v w e)
  exact ne.2.2.2 (h.inj v z e)

theorem noTriangle {A B D : Finset (Fin 5)} (a : A.card = 2) (b : B.card = 2)
    (d : D.card = 2) (i : Disjoint A B) (j : Disjoint B D) (k : Disjoint D A) : False := by
  have h := card_le_univ ((A ∪ B) ∪ D)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨k.symm,j⟩),
    card_union_of_disjoint i,a,b,d,Fintype.card_fin] at h
  omega

end Quartic.Neon
