import Quartic.SixFlow

namespace Quartic.Six.Flow
open Finset
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}
variable (v : Flow R u T)
include v

theorem fresh (f : A → Fin 4) (inj : Function.Injective f) (l : I)
    (many : ∃ x y, u x = l ∧ u y = l ∧ x ≠ y)
    (live : ∃ a b, T a b) (off : ¬∃ x y, u x = l ∧ T x y) :
    ∃ c : Fin 4, ∀ z, c = f z → u z ≠ l ∧ ¬∃ t, T t z := by
  classical
  obtain ⟨x,y,h,k,n⟩ := many
  have unused (t : A) (ht : u t ≠ l) (no : ¬∃ s, T s t) :
      ∀ z, f t = f z → u z ≠ l ∧ ¬∃ a, T a z := by
    intro z e; rw [← inj e]; exact ⟨ht,no⟩
  by_cases use : ∃ t z, u z ≠ l ∧ T t z
  · obtain ⟨t,z,o,e⟩ := use
    have m : u t ≠ l := fun w => off ⟨t,z,w,e⟩
    have all := v.four n (ne_of_apply_ne u (h.trans_ne m.symm))
      (ne_of_apply_ne u (h.trans_ne o.symm)) (ne_of_apply_ne u (k.trans_ne m.symm))
      (ne_of_apply_ne u (k.trans_ne o.symm)) (ne_of_apply_ne u (v.diff e))
    refine ⟨f t,unused _ m ?_⟩
    rintro ⟨a,i⟩
    rcases all a with rfl|rfl|rfl|rfl
    · exact off ⟨_,_,h,i⟩
    · exact off ⟨_,_,k,i⟩
    · exact v.diff i rfl
    exact v.onward i e rfl
  by_cases w : ∃ t, u t ≠ l
  · obtain ⟨t,j⟩ := w
    exact ⟨f t,unused _ j (fun ⟨s,e⟩ => use ⟨s,_,j,e⟩)⟩
  obtain ⟨a,b,e⟩ := live
  exact (w ⟨a,fun j => off ⟨a,b,j,e⟩⟩).elim

theorem plan [Fintype A] [Fintype I] (live : ∃ a b, T a b) :
    ∃ h m f, Paint R u T h m f := by
  classical
  by_cases dup : ∃ x y a b, T x a ∧ T y b ∧ u x = u y ∧ x ≠ y
  · obtain ⟨x,y,a,b,i,j,e,n⟩ := dup
    exact v.second i j e n
  let f : A → Fin 4 := fun a => Fin.castLE
    (by simpa using v.cap univ) (Fintype.equivFin A a)
  have inj : Function.Injective f :=
    fun a b e => (Fintype.equivFin A).injective (Fin.ext (congrArg (fun t : Fin 4 => t.val) e))
  let send (l : I) := ∃ x y, u x = l ∧ T x y
  let many (l : I) := ∃ x y, u x = l ∧ u y = l ∧ x ≠ y
  let P (l : I) := send l ∨ many l
  let F (l : I) (c : Fin 4) := ∃ z, u z = l ∧ c = f z
  have ex (l) : ∃ c, (∀ x y, u x = l → T x y → c = f y) ∧
      (P l → ¬F l c) ∧
      (many l → ¬send l → ∀ z, c = f z → u z ≠ l ∧ ¬∃ t, T t z) := by
    by_cases s : send l
    · obtain ⟨x,y,i,j⟩ := id s
      refine ⟨f y,?_,?_,fun _ w => (w s).elim⟩
      · intro a b k t
        have eq : x = a := Classical.byContradiction fun n => dup ⟨x,a,y,b,j,t,i.trans k.symm,n⟩
        subst a; exact congrArg f (v.src j t)
      rintro _ ⟨z,q,e⟩
      exact v.diff j (i.trans (q.symm.trans (congrArg u (inj e).symm)))
    by_cases m : many l
    · obtain ⟨c,g⟩ := v.fresh f inj l m live s
      exact ⟨c,fun x y i j => (s ⟨x,y,i,j⟩).elim,
        fun _ ⟨z,k,e⟩ => (g z e).1 k,fun _ _ => g⟩
    exact ⟨0,fun x y i j => (s ⟨x,y,i,j⟩).elim,
      fun a => (a.elim s m).elim,fun w => (m w).elim⟩
  choose b guide using ex
  have far {l n} (e : l ≠ n) (s : send l) (p : P n) : b l ≠ b n := by
    obtain ⟨x,y,i,j⟩ := s
    rw [(guide l).1 x y i j]
    intro d
    by_cases t : send n
    · obtain ⟨a,z,k,w⟩ := t
      rw [(guide n).1 a z k w] at d
      have eq := inj d
      subst z
      exact e (i.symm.trans ((congrArg u (v.dst j w)).trans k))
    exact ((guide n).2.2 (p.resolve_left t) t y d.symm).2 ⟨x,j⟩
  have adj (l n) (pl : P l) (pn : P n) (r : R l n) : b l ≠ b n := by
    have e := sep v.s r
    by_cases sl : send l
    · exact far e sl pn
    by_cases sn : send n
    · exact (far e.symm sn pl).symm
    obtain ⟨x,y,h,k,j⟩ := pl.resolve_left sl
    obtain ⟨a,d,q,o,t⟩ := pn.resolve_left sn
    have cut {i z} (hi : u i = l) (hz : u z = n) : i ≠ z :=
      ne_of_apply_ne u (hi.trans_ne (e.trans_eq hz.symm))
    have all := v.four j (cut h q) (cut h o) (cut k q) (cut k o) t
    obtain ⟨i,z,w⟩ := live
    rcases all i with rfl|rfl|rfl|rfl
    · exact (sl ⟨_,_,h,w⟩).elim
    · exact (sl ⟨_,_,k,w⟩).elim
    · exact (sn ⟨_,_,q,w⟩).elim
    exact (sn ⟨_,_,o,w⟩).elim
  obtain ⟨h,sp,ok,diff⟩ := extendList v.s v.d P b F (fun l => (guide l).2.1) adj (by
    rintro l o c d ⟨x,i,rfl⟩ ⟨y,j,rfl⟩
    exact congrArg f (Classical.byContradiction fun w => o (.inr ⟨x,y,i,j,w⟩)))
  refine ⟨h,fun _ => False,f,diff,fun {_} w => w.elim,inj,
    fun x w => ok _ ⟨x,rfl,w.symm⟩,fun _ w => w.elim,?_⟩
  intro x y i
  exact .inl ((sp _ (.inl ⟨x,y,rfl,i⟩)).trans ((guide _).1 x y rfl i)).symm

end Quartic.Six.Flow

