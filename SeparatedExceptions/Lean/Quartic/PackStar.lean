import Quartic.PackSlot
namespace Quartic.Pack
open Finset Six Six.Table
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}

noncomputable def spareHue (m : I → Prop) (i : I) : Fin 6 := by
  classical
  exact if m i then hi 3 else 1

def Special (R : I → I → Prop) (h : I → Fin 4) (m : I → Prop) :=
  ∀ i, m i → h i ≠ 3 ∧ ∀ j, R i j → h j ≠ 3

structure Ready (u : A → I) (T : A → A → Prop) (h : I → Fin 4) (m : I → Prop)
    (f : A → Fin 6) : Prop where
  inj : Function.Injective f
  nz : ∀ x, f x ≠ 0
  avoid : ∀ x, f x ≠ hi (h (u x))
  third : ∀ x, f x ≠ spareHue m (u x)
  hit : ∀ ⦃x y⦄, T x y → f y = hi (h (u x)) ∨ f x = spareHue m (u y)

theorem Ready.congr {h h' : I → Fin 4} {m m' : I → Prop} {f : A → Fin 6}
    (r : Ready u T h m f) (a : ∀ x, h' (u x) = h (u x)) (d : ∀ x, m' (u x) ↔ m (u x)) :
    Ready u T h' m' f := by
  classical
  have e (x) : spareHue m' (u x) = spareHue m (u x) := by simp only [spareHue,d x]
  refine ⟨r.inj,r.nz,fun x => ?_,fun x => ?_,fun x y t => ?_⟩
  · rw [a]; exact r.avoid x
  · rw [e]; exact r.third x
  rw [a,e]; exact r.hit t

variable (v : Flow R u T) {h : I → Fin 4} {m : I → Prop}
include v

theorem regular [Fintype I] [Fintype A] (thin : Thin u) (fit : Fit R h)
    (spec : Special R h m) (clean : ∀ x, ¬m (u x))
    (isolate : ∀ i, m i → ∀ x, ¬ R i (u x))
    (single : ∀ x y a d, T x a → T y d → u x = u y → x = y) :
    ∃ h' : I → Fin 4, Fit R h' ∧ Special R h' m ∧
      (∀ i, (¬∃ x, u x = i) → h' i = h i) ∧ ∃ f, Ready u T h' m f := by
  classical
  obtain ⟨b,inj,far⟩ := keyLists v h
  obtain ⟨f,df,ok,hit⟩ := slots v thin b inj single
  let P (i) := Key u T i ∨ ¬∃ x, u x = i
  let z (i) := if Key u T i then b i else h i
  let F (i) (k) := ∃ x, u x = i ∧ f x = k
  have good (i) (p : P i) : ¬ F i (z i) := by
    rintro ⟨x,rfl,e⟩
    have k := p.resolve_right (fun n => n ⟨x,rfl⟩)
    exact ok x k (by simpa only [z,if_pos k] using e)
  have adj (i j) (p : P i) (q : P j) (a : R i j) : z i ≠ z j := by
    unfold z
    split_ifs with k l l
    · exact fun e => v.s.1 _ (inj _ _ k l e ▸ a : R j j)
    · exact far _ _ k a (q.resolve_left l)
    · exact (far _ _ l (v.s.2 _ _ a) (p.resolve_left k)).symm
    exact fit a
  have small (i) (n : ¬P i) (a b) (a1 : F i a) (b1 : F i b) : a = b := by
    obtain ⟨x,k,rfl⟩ := a1
    obtain ⟨y,l,rfl⟩ := b1
    exact congrArg f (Classical.byContradiction fun w => n (.inl (.inr ⟨x,y,k,l,w⟩)))
  obtain ⟨j,keep,miss,d⟩ := extendList v.s v.d P z F good adj small
  have same (i) (n : ¬∃ x, u x = i) : j i = h i := by
    rw [keep i (.inr n)]
    exact if_neg (fun k => n (touched k))
  refine ⟨j,d,?_,same,fun x => hi (f x),?_,?_,?_,?_,?_⟩
  · intro i t
    have a := spec i t
    rw [same i (by rintro ⟨x,rfl⟩; exact clean x t)]
    refine ⟨a.1,fun l e => ?_⟩
    rw [same l (by rintro ⟨x,rfl⟩; exact isolate i t x e)]
    exact a.2 l e
  · exact fun _ _ e => df (hiInj e)
  · exact fun _ => (by decide : ∀ i, hi i ≠ 0) _
  · exact fun x e => miss _ ⟨x,rfl,hiInj e⟩
  · intro x
    simp only [spareHue,if_neg (clean x)]
    exact (by decide : ∀ i, hi i ≠ 1) _
  intro x y t
  have k : Key u T (u x) := .inl ⟨_,_,rfl,t⟩
  left
  rw [keep _ (.inl k),hit _ _ t]
  simp only [z,if_pos k]

end Quartic.Pack
