import Quartic.PackDouble

namespace Quartic.Pack
open Finset Six
variable {I P : Type} [Fintype I] [Fintype P] {A : P → Type} [∀ p, Fintype (A p)]
  {R : I → I → Prop} {u : ∀ p, A p → I} {T : ∀ p, A p → A p → Prop}

structure Stage (R : I → I → Prop) (u : ∀ p, A p → I) (T : ∀ p, A p → A p → Prop)
    (S : Finset P) (h : I → Fin 4) (m : I → Prop) : Prop where
  fit : Fit R h
  spec : Special R h m
  done : ∀ p ∈ S, ∃ f, Ready (u p) (T p) h m f
  low : ∀ p, p ∉ S → ∀ x, h (u p x) ≠ 3
  clean : ∀ p, p ∉ S → ∀ x, ¬ m (u p x)
  far : ∀ p, p ∉ S → ∀ i, m i → ∀ x, ¬ R i (u p x)

/-- An arbitrary number of stars. The contact blocks belonging to distinct
stars must be different. They may be adjacent, even on several sides. -/
theorem jointly (s : Simple R) (d : AtMost R 2) (v : ∀ p, Flow R (u p) (T p))
    (thin : ∀ p, Thin (u p))
    (apart : ∀ p q x y, u p x = u q y → p = q) :
    ∃ h m, Fit R h ∧ Special R h m ∧ ∀ p, ∃ f, Ready (u p) (T p) h m f := by
  classical
  have go (S : Finset P) : ∃ h m, Stage R u T S h m := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨h,_,a,b⟩ := extendList s d (fun _ => False) (fun _ => 0) (fun _ i => i = 3)
        (fun _ w => w.elim) (fun _ _ w => w.elim) (fun _ _ _ _ i j => i.trans j.symm)
      exact ⟨h,fun _ => False,b,fun _ n => n.elim,fun _ i => by simp at i,
        fun _ _ _ => a _,fun _ _ _ t => t,fun _ _ _ n => n.elim⟩
    | @insert p S n ih =>
      obtain ⟨h,m,r⟩ := ih
      have diff {q} (i : q ∈ S) : q ≠ p := fun e => n (e ▸ i)
      by_cases dup : ∃ x y a b, T p x a ∧ T p y b ∧ u p x = u p y ∧ x ≠ y
      · obtain ⟨x,y,a,b,i,j,e,w⟩ := dup
        obtain ⟨nb,k⟩ := double (v p) i j e w r.fit (r.clean p n) (r.low p n)
        refine ⟨h,fun l => m l ∨ l = u p x,r.fit,?_,?_,?_,?_,?_⟩
        · rintro l (t|rfl)
          · exact r.spec _ t
          refine ⟨r.low p n _,fun j a => ?_⟩
          obtain ⟨z,rfl⟩ := nb j a
          exact r.low p n _
        · intro q t
          rcases mem_insert.mp t with rfl|t
          · exact k
          obtain ⟨f,a⟩ := r.done q t
          exact ⟨f,a.congr (fun _ => rfl) (fun l =>
            or_iff_left (fun z => diff t (apart _ _ _ _ z)))⟩
        · exact fun q k => r.low q (fun t => k (mem_insert_of_mem t))
        · rintro q k l (t|t)
          · exact r.clean q (fun i => k (mem_insert_of_mem i)) l t
          exact k (mem_insert.mpr (.inl (apart _ _ _ _ t)))
        · rintro q k l (t|rfl) z a
          · exact r.far q (fun i => k (mem_insert_of_mem i)) _ t z a
          obtain ⟨b,bh⟩ := nb _ a
          exact k (mem_insert.mpr (.inl (apart _ _ _ _ bh.symm)))
      have one : ∀ x y a b, T p x a → T p y b → u p x = u p y → x = y :=
        fun x y a b i j e => Classical.byContradiction fun w => dup ⟨x,y,a,b,i,j,e,w⟩
      obtain ⟨h',f,t,same,z⟩ := regular (v p) (thin p) r.fit r.spec (r.clean p n) (r.far p n) one
      have keep (q) (l : q ≠ p) (x) := same (u q x) (by
        rintro ⟨y,e⟩
        exact l (apart _ _ _ _ e.symm))
      refine ⟨h',m,f,t,?_,?_,fun q k => r.clean q (fun i => k (mem_insert_of_mem i)),
        fun q k => r.far q (fun i => k (mem_insert_of_mem i))⟩
      · intro q i
        rcases mem_insert.mp i with rfl|i
        · exact z
        obtain ⟨l,b⟩ := r.done q i
        exact ⟨l,b.congr (keep q (diff i)) (fun _ => Iff.rfl)⟩
      intro q k x
      rw [keep q (fun i => k (mem_insert.mpr (.inl i)))]
      exact r.low _ (fun i => k (mem_insert_of_mem i)) _
  obtain ⟨h,m,r⟩ := go univ
  exact ⟨h,m,r.fit,r.spec,fun p => r.done p (mem_univ _)⟩

end Quartic.Pack
