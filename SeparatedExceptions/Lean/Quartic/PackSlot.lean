import Quartic.PackLists
namespace Quartic.Pack
open Finset Six
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}
variable (v : Flow R u T)
include v
def Thin (u : A → I) := ∀ x y z, u x = u y → u x = u z → x ≠ y → x ≠ z → y = z

theorem remote {i : I} (m : Many u i) (n : ¬Send u T i)
    (out : ∃ x, u x ≠ i) : ∃ x, u x ≠ i ∧ ¬∃ y, T y x := by
  obtain ⟨a,b,h,k,d⟩ := m
  obtain ⟨x,s⟩ := out
  by_cases e : ∃ y, T y x
  · obtain ⟨y,j⟩ := e
    have t : u y ≠ i := fun f => n ⟨_,_,f,j⟩
    have all := v.four d (ne_of_apply_ne u (h.trans_ne s.symm))
      (ne_of_apply_ne u (h.trans_ne t.symm)) (ne_of_apply_ne u (k.trans_ne s.symm))
      (ne_of_apply_ne u (k.trans_ne t.symm)) (ne_of_apply_ne u (v.diff j).symm)
    refine ⟨y,t,?_⟩
    rintro ⟨z,l⟩
    rcases all z with rfl|rfl|rfl|rfl
    · exact n ⟨_,_,h,l⟩
    · exact n ⟨_,_,k,l⟩
    · exact v.onward l j rfl
    exact v.diff l rfl
  exact ⟨x,s,e⟩

theorem slots [Fintype A] (small : Thin u) (b : I → Fin 4)
    (inj : ∀ i j, Key u T i → Key u T j → b i = b j → i = j)
    (single : ∀ x y a d, T x a → T y d → u x = u y → x = y) :
    ∃ f : A → Fin 4, Function.Injective f ∧ (∀ x, Key u T (u x) → f x ≠ b (u x)) ∧
      (∀ x y, T x y → f y = b (u x)) := by
  classical
  let L (y : A) := univ.filter (fun c : Fin 4 =>
    (∀ x, T x y → c = b (u x)) ∧ (Key u T (u y) → c ≠ b (u y)))
  have pin {x y} (e : T x y) : b (u x) ∈ L y := by
    refine mem_filter.mpr ⟨mem_univ _,fun z t => congrArg (fun a => b (u a)) (v.dst e t),?_⟩
    exact fun k w => v.diff e (inj _ _ (.inl ⟨x,y,rfl,e⟩) k w)
  have loose {x} (n : ¬∃ y, T y x) (c : Fin 4) (ok : Key u T (u x) → c ≠ b (u x)) :
      c ∈ L x := mem_filter.mpr ⟨mem_univ _,fun y t => (n ⟨y,t⟩).elim,ok⟩
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion L).card := by
    intro S
    have cap := v.cap S
    by_cases p : ∃ x ∈ S, ¬∃ y, T y x
    · obtain ⟨x,m,n⟩ := p
      by_cases three : S.card ≤ 3
      · have sub : (univ : Finset (Fin 4)).erase (b (u x)) ⊆ S.biUnion L := by
          intro c k
          exact mem_biUnion.mpr ⟨x,m,loose n c (fun _ => (mem_erase.mp k).1)⟩
        have := card_le_card sub
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at this
        omega
      have eq := eq_of_subset_of_card_le (subset_univ S) (show (univ : Finset A).card ≤ S.card by
        have := v.cap univ; omega)
      have all (y : A) := show y ∈ S by rw [eq]; exact mem_univ _
      have sub : (univ : Finset (Fin 4)) ⊆ S.biUnion L := by
        intro c _
        by_cases good : Key u T (u x) → c ≠ b (u x)
        · exact mem_biUnion.mpr ⟨x,m,loose n c good⟩
        have k : Key u T (u x) := Classical.byContradiction (fun a => good (fun i => (a i).elim))
        have w : c = b (u x) := Classical.byContradiction fun a => good (fun _ => a)
        subst c
        by_cases sn : Send u T (u x)
        · obtain ⟨z,t,r,e⟩ := sn
          exact mem_biUnion.mpr ⟨t,all _,by rw [←r]; exact pin e⟩
        have many := k.resolve_left sn
        have out : ∃ y, u y ≠ u x := by
          apply Classical.byContradiction
          intro h
          have same (z) : u x = u z := (Classical.byContradiction fun e => h ⟨z,e⟩).symm
          obtain ⟨y,_,d⟩ := exists_mem_ne (show 1 < S.card by omega) x
          have l : S ⊆ {x,y} := by
            intro z _
            rw [mem_insert,mem_singleton]
            by_cases e : x = z
            · exact .inl e.symm
            exact .inr (small _ _ _ (same y) (same z) d.symm e).symm
          have := (card_le_card l).trans card_le_two
          omega
        obtain ⟨z,d,e⟩ := remote v many sn out
        exact mem_biUnion.mpr ⟨z,all _,loose e _ (fun a r => d (inj _ _ k a r).symm)⟩
      have := card_le_card sub
      rw [card_univ,Fintype.card_fin] at this
      omega
    have back (x : ↥S) : ∃ y, T y x.val := Classical.byContradiction fun n => p ⟨_,x.property,n⟩
    choose a ha using back
    let f (x : ↥S) := b (u (a x))
    have fi : Function.Injective f := by
      intro x y l
      have h := inj _ _ (.inl ⟨_,_,rfl,ha x⟩) (.inl ⟨_,_,rfl,ha y⟩) l
      have t := single _ _ _ _ (ha x) (ha y) h
      exact Subtype.ext (v.src (ha x) (t.symm ▸ ha y : T (a x) y.val))
    have sub : univ.image f ⊆ S.biUnion L := by
      intro c h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨_,x.property,pin (ha x)⟩
    simpa only [card_image_of_injective _ fi,card_univ,Fintype.card_coe] using card_le_card sub
  obtain ⟨f,a,k⟩ := (finite_hall L).mp hall
  exact ⟨f,a,fun x => (mem_filter.mp (k x)).2.2,fun x y => (mem_filter.mp (k y)).2.1 x⟩
end Quartic.Pack
