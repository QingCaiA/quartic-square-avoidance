import Quartic.PackStar
namespace Quartic.Pack
open Finset Six
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}
  {h : I → Fin 4} {m : I → Prop} {x y a b : A}

/-- A repeated sender absorbs the changed third colour. Its two neighbours
belong to this very star, so neither imposes an external side condition. -/
theorem double (v : Flow R u T) (i : T x a) (j : T y b) (eq : u x = u y) (xy : x ≠ y)
    (fit : Fit R h) (clean : ∀ z, ¬m (u z)) (low : ∀ z, h (u z) ≠ 3) :
    (∀ z, R (u x) z → ∃ t, u t = z) ∧ ∃ f, Ready u T h (fun l => m l ∨ l = u x) f := by
  classical
  have yz : u a ≠ u b := fun e => xy (v.across i j eq e)
  have X := v.diff i
  have Y := v.diff j
  have Z := eq.trans_ne Y
  have W := eq.symm.trans_ne X
  have xa := ne_of_apply_ne u X
  have xb := ne_of_apply_ne u Z
  have ya := ne_of_apply_ne u W
  have yb := ne_of_apply_ne u Y
  have ab := ne_of_apply_ne u yz
  have all := v.four xy xa xb ya yb ab
  have only {s t} (k : T s t) : (s = x ∧ t = a) ∨ (s = y ∧ t = b) := by
    have back (h : u s ≠ u x) (l : u t ≠ u x) : False := by
      rcases all t with rfl|rfl|rfl|rfl
      · exact l rfl
      · exact l eq.symm
      · exact h (congrArg u (v.dst k i))
      exact h ((congrArg u (v.dst k j)).trans eq.symm)
    rcases all s with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,v.src k i⟩
    · exact .inr ⟨rfl,v.src k j⟩
    · exact (back X.symm (v.onward i k).symm).elim
    exact (back Z.symm (fun e => v.onward j k (eq.symm.trans e.symm))).elim
  have nb : R (u x) (u b) := eq.symm ▸ v.adj j
  have hx := fit (v.adj i)
  have ha := low a
  have hv := low x
  let f (t : A) : Fin 6 := if t = x then hi (h (u a)) else if t = y then 1
    else if t = a then hi (h (u x)) else hi 3
  have fx : f x = hi (h (u a)) := by simp [f]
  have fy : f y = 1 := by simp [f,xy.symm]
  have fa : f a = hi (h (u x)) := by simp [f,xa.symm,ya.symm]
  have fb : f b = hi 3 := by simp [f,xb.symm,yb.symm,ab.symm]
  have nz : ∀ i, hi i ≠ 0 := by decide
  have one : ∀ i, hi i ≠ 1 := by decide
  have ne : ∀ i j, hi i = hi j ↔ i = j := fun _ _ => hiInj.eq_iff
  refine ⟨?_,f,?_,?_,?_,?_,?_⟩
  · intro z e
    rcases Neon.twoOnly v.d yz (v.adj i) nb e with rfl|rfl <;> exact ⟨_,rfl⟩
  · intro l n e
    rcases all l with rfl|rfl|rfl|rfl <;> rcases all n with rfl|rfl|rfl|rfl <;>
      first | rfl | simp [fx,fy,fa,fb,ne,hx,hx.symm,ha,ha.symm,hv,hv.symm,one,
        fun i => (one i).symm] at e
  · intro l
    rcases all l with rfl|rfl|rfl|rfl <;> simp [fx,fy,fa,fb,nz]
  · intro l
    rcases all l with rfl|rfl|rfl|rfl <;>
      simp [fx,fy,fa,fb,ne,hx,hx.symm,one,fun i => (one i).symm,fun i => (low i).symm]
  · intro l
    rcases all l with rfl|rfl|rfl|rfl <;>
      simp [fx,fy,fa,fb,spareHue,←eq,clean,ne,ha,X.symm,Z.symm,one,fun i => (one i).symm]
  intro l n e
  rcases only e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl fa
  right
  simp [fy,spareHue,clean,Z.symm]

end Quartic.Pack
