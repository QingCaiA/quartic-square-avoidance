import Quartic.SixLocal
import Quartic.Hall

namespace Quartic.Pack
open Finset Six
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}

def Many (u : A → I) (l : I) := ∃ x y, u x = l ∧ u y = l ∧ x ≠ y
def Send (u : A → I) (T : A → A → Prop) (l : I) := ∃ x y, u x = l ∧ T x y
def Key (u : A → I) (T : A → A → Prop) (l : I) := Send u T l ∨ Many u l
def Fit (R : I → I → Prop) (h : I → Fin 4) := ∀ ⦃i j⦄, R i j → h i ≠ h j

theorem touched {i : I} (k : Key u T i) : ∃ x, u x = i := by
  rcases k with ⟨x,_,e,_⟩|⟨x,_,e,_⟩ <;> exact ⟨x,e⟩

variable (v : Flow R u T)
include v

theorem twoMany {i j : I} (a : Many u i) (b : Many u j) (n : i ≠ j) :
    ∀ x, u x = i ∨ u x = j := by
  obtain ⟨x,y,e,f,d⟩ := a
  obtain ⟨l,m,r,s,t⟩ := b
  have cut {a b} (p : u a = i) (q : u b = j) := ne_of_apply_ne u (p.trans_ne (n.trans_eq q.symm))
  intro z
  rcases v.four d (cut e r) (cut e s) (cut f r) (cut f s) t z with rfl|rfl|rfl|rfl
  · exact .inl e
  · exact .inl f
  · exact .inr r
  · exact .inr s

theorem fullClosed [Fintype A] (all : ∀ a, Key u T (u a)) (inj : Function.Injective u)
    {i j : I} (m : Key u T i) (e : R i j) : ∃ a, u a = j := by
  have out (a : A) : ∃ b, T a b := by
    rcases all a with ⟨x,y,k,t⟩|⟨x,y,k,l,n⟩
    · exact ⟨y,inj k ▸ t⟩
    exact (n (inj (k.trans l.symm))).elim
  choose f d using out
  have su := Finite.surjective_of_injective (f := f)
    (fun a b h => v.dst (d a) (show T b (f a) from h.symm ▸ d b))
  obtain ⟨a,rfl⟩ := touched m
  obtain ⟨b,h⟩ := su a
  have w : T b a := h ▸ d b
  rcases Neon.twoOnly v.d (v.onward w (d a)) (v.s.2 _ _ (v.adj w)) (v.adj (d a)) e with rfl|rfl
  · exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

/-- Recolour the core of a single star. Neighbouring colours outside this star
are arbitrary. No spacing is required between two *adjacent* contact blocks. -/
theorem keyLists [Fintype I] [Fintype A] (old : I → Fin 4) :
    ∃ b : I → Fin 4,
      (∀ i j, Key u T i → Key u T j → b i = b j → i = j) ∧
      ∀ i j, Key u T i → R i j → (¬∃ x, u x = j) → b i ≠ old j := by
  classical
  let B := {i : I // Key u T i}
  let L (i : B) := univ.filter fun j => R i.val j ∧ ¬∃ x, u x = j
  let C (i : B) := (univ : Finset (Fin 4)) \ ((L i).image old)
  have hall : ∀ S : Finset B, S.card ≤ (S.biUnion C).card := by
    intro S
    let A' := univ.image u
    let S' := S.image (fun i : B => i.val)
    have sub : S' ⊆ A' := by
      intro i e
      obtain ⟨x,_,rfl⟩ := mem_image.mp e
      obtain ⟨y,d⟩ := touched x.property
      exact mem_image.mpr ⟨y,mem_univ _,d⟩
    have eq : S'.card = S.card := card_image_of_injective _ Subtype.val_injective
    have lim := card_le_card sub
    have a : A'.card ≤ (univ : Finset A).card := card_image_le
    have cap := v.cap univ
    have goal (i : B) (m : i ∈ S) (n : (L i).card + S.card ≤ 4) :
        S.card ≤ (S.biUnion C).card := by
      suffices S.card ≤ (C i).card from this.trans (card_le_card (subset_biUnion_of_mem C m))
      have q := card_image_le (s := L i) (f := old)
      unfold C
      rw [card_sdiff (subset_univ _),
        card_univ,Fintype.card_fin]
      omega
    by_cases small : S.card ≤ 2
    · rcases S.eq_empty_or_nonempty with rfl|⟨i,m⟩
      · simp
      have k : (L i).card ≤ 2 := v.d i _ (fun _ e => (mem_filter.mp e).2.1)
      exact goal i m (by omega)
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < S.card by omega)
    by_cases three : S.card = 3
    · have snd : ∃ j ∈ S, Send u T j.val := by
        apply Classical.byContradiction
        intro no
        have many (k : B) (p : k ∈ S) := k.property.resolve_left (fun t => no ⟨k,p,t⟩)
        obtain ⟨j,l,d⟩ := exists_mem_ne (show 1 < S.card by omega) i
        have bound : S' ⊆ {j.val,i.val} := by
          intro x e
          obtain ⟨k,_,rfl⟩ := mem_image.mp e
          obtain ⟨z,w⟩ := touched k.property
          rw [←w,mem_insert,mem_singleton]
          exact twoMany v (many j l) (many i m) (fun h => d (Subtype.ext h)) z
        have := (card_le_card bound).trans card_le_two
        omega
      obtain ⟨j,l,x,y,h,t⟩ := snd
      have n : u y ∉ L j := fun k => (mem_filter.mp k).2.2 ⟨y,rfl⟩
      have k := v.d j (insert (u y) (L j)) (by
        intro z k
        rcases mem_insert.mp k with rfl|k
        · exact h ▸ v.adj t
        exact (mem_filter.mp k).2.1)
      rw [card_insert_of_not_mem n] at k
      exact goal j l (by omega)
    have inj : Function.Injective u := by
      intro x y h
      exact (card_image_iff (s := univ) (f := u)).mp (show A'.card = (univ : Finset A).card by omega)
        (mem_univ x) (mem_univ y) h
    have all (x : A) : Key u T (u x) := by
      have e : S' = A' := eq_of_subset_of_card_le sub (by omega)
      have w : u x ∈ S' := e.symm ▸ mem_image_of_mem u (mem_univ x)
      obtain ⟨j,_,p⟩ := mem_image.mp w
      exact p ▸ j.property
    have em : L i = ∅ := eq_empty_iff_forall_not_mem.mpr fun j z =>
      (mem_filter.mp z).2.2 (fullClosed v all inj i.property (mem_filter.mp z).2.1)
    exact goal i m (by rw [em,card_empty]; omega)
  obtain ⟨f,inj,ok⟩ := (finite_hall C).mp hall
  refine ⟨fun i => if w : Key u T i then f ⟨i,w⟩ else 0,?_,?_⟩
  · intro i j m n e
    simp only [dif_pos m,dif_pos n] at e
    exact congrArg Subtype.val (inj e)
  intro i j m n d e
  simp only [dif_pos m] at e
  exact (mem_sdiff.mp (ok ⟨i,m⟩)).2 (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,n,d⟩,e.symm⟩)

end Quartic.Pack
