import Quartic.NeonBound

namespace Quartic.Six
open Finset
variable {I A : Type} {R : I → I → Prop} {u : A → I} {T : A → A → Prop}

structure Flow (R : I → I → Prop) (u : A → I) (T : A → A → Prop) : Prop where
  s : Simple R
  d : AtMost R 2
  cap : ∀ S : Finset A, S.card ≤ 4
  adj : ∀ ⦃x y⦄, T x y → R (u x) (u y)
  src : ∀ ⦃x y z⦄, T x y → T x z → y = z
  dst : ∀ ⦃x y z⦄, T x y → T z y → x = z
  across : ∀ ⦃x y z w⦄, T x y → T z w → u x = u z → u y = u w → x = z
  onward : ∀ ⦃x y z⦄, T x y → T y z → u x ≠ u z

structure Paint (R : I → I → Prop) (u : A → I) (T : A → A → Prop)
    (h : I → Fin 4) (m : I → Prop) (f : A → Fin 4) : Prop where
  dif : ∀ ⦃X Y⦄, R X Y → h X ≠ h Y
  pin : ∀ ⦃X⦄, m X → ∀ Y, h Y ≠ 3
  inj : Function.Injective f
  avoid : ∀ x, f x ≠ h (u x)
  mark : ∀ x, m (u x) → f x ≠ 3
  hit : ∀ ⦃x y⦄, T x y → f y = h (u x) ∨ (m (u y) ∧ f x = 3)

theorem extendList [Fintype I] (s : Simple R) (d : AtMost R 2)
    (P : I → Prop) (b : I → Fin 4) (F : I → Fin 4 → Prop)
    (good : ∀ i, P i → ¬F i (b i))
    (adj : ∀ i j, P i → P j → R i j → b i ≠ b j)
    (small : ∀ i, ¬P i → ∀ a c, F i a → F i c → a = c) :
    ∃ h : I → Fin 4, (∀ i, P i → h i = b i) ∧ (∀ i, ¬F i (h i)) ∧
      ∀ ⦃i j⦄, R i j → h i ≠ h j := by
  classical
  let S := univ.filter P
  have build (L : Finset I) : ∃ h : I → Fin 4, (∀ i, P i → h i = b i) ∧
      (∀ i ∈ S ∪ L, ¬F i (h i)) ∧ ∀ i ∈ S ∪ L, ∀ j ∈ S ∪ L, R i j → h i ≠ h j := by
    induction L using Finset.induction_on with
    | empty =>
      simp only [union_empty,S,mem_filter,mem_univ,true_and]
      exact ⟨b,fun _ _ => rfl,good,fun i a j c => adj i j a c⟩
    | @insert i L _ ih =>
      obtain ⟨h,a,c,e⟩ := ih
      rw [union_insert]
      by_cases ni : i ∈ S ∪ L
      · rw [insert_eq_of_mem ni]; exact ⟨h,a,c,e⟩
      have np : ¬P i := fun t => ni (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩))
      let N := (S ∪ L).filter (R i)
      let B := univ.filter (F i)
      have bn : (N.image h).card ≤ 2 := card_image_le.trans (d i _ (fun _ t => (mem_filter.mp t).2))
      have bb : B.card ≤ 1 := card_le_one.mpr fun _ l _ t =>
        small i np _ _ (mem_filter.mp l).2 (mem_filter.mp t).2
      obtain ⟨z,_,m⟩ := not_subset.mp (show ¬univ ⊆ N.image h ∪ B from by
        intro sub
        have w := (card_le_card sub).trans (card_union_le _ _)
        rw [card_univ,Fintype.card_fin] at w
        omega)
      have away {j} (p : j ∈ S ∪ L) (r : R i j) : z ≠ h j :=
        fun f => m (mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨p,r⟩,f.symm⟩))
      have ne {j} (p : j ∈ S ∪ L) : j ≠ i := fun l => ni (l ▸ p)
      refine ⟨fun j => if j = i then z else h j,fun j l => ?_,?_,?_⟩
      · simp only [if_neg (show j ≠ i from fun t => np (t ▸ l))]; exact a _ l
      · intro j p
        rcases mem_insert.mp p with rfl|p
        · simp only [if_pos rfl]; exact fun l => m (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩))
        simp only [if_neg (ne p)]; exact c j p
      intro j pj k pk r
      rcases mem_insert.mp pj with rfl|jj <;> rcases mem_insert.mp pk with rfl|kk
      · exact (s.1 _ r).elim
      · simpa only [if_pos rfl,if_neg (ne kk)] using away kk r
      · simpa only [if_pos rfl,if_neg (ne jj)] using (away jj (s.2 _ _ r)).symm
      simp only [if_neg (ne jj),if_neg (ne kk)]
      exact e _ jj _ kk r
  obtain ⟨h,a,c,e⟩ := build univ
  exact ⟨h,a,fun i => c i (mem_union_right _ (mem_univ _)),fun {_ _} => e _ (mem_union_right _ (mem_univ _)) _ (mem_union_right _ (mem_univ _))⟩

namespace Flow
variable (v : Flow R u T) {x y a b : A}
include v

theorem diff (i : T x y) : u x ≠ u y :=
  fun e => v.s.1 _ (show R (u y) (u y) by simpa only [e] using v.adj i)

theorem four (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (ab : a ≠ b)
    (z : A) : z = x ∨ z = y ∨ z = a ∨ z = b := by
  classical
  by_contra n
  simp only [not_or] at n
  have l := v.cap {z,x,y,a,b}
  simp [n,xy,xa,xb,ya,yb,ab] at l

theorem second [Fintype I] (i : T x a) (j : T y b) (eq : u x = u y) (xy : x ≠ y) :
    ∃ h m f, Paint R u T h m f := by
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
  let P (l : I) := l = u x ∨ l = u a ∨ l = u b
  let c (l : I) : Fin 4 := if l = u x then 0 else if l = u a then 1 else 2
  have good (l) (_ : P l) : c l ≠ 3 := by unfold c; split_ifs <;> decide
  have adj (l n) (pl : P l) (pn : P n) (r : R l n) : c l ≠ c n := by
    rcases pl with rfl|rfl|rfl <;> rcases pn with rfl|rfl|rfl <;>
      first | exact (v.s.1 _ r).elim | simp [c,X.symm,Z.symm,yz.symm]
  obtain ⟨h,k,d,r⟩ := extendList v.s v.d P c (fun _ m => m = 3) good adj
    (fun _ _ _ _ l n => l.trans n.symm)
  have hx : h (u x) = 0 := by rw [k _ (.inl rfl)]; simp [c]
  have ha : h (u a) = 1 := by rw [k _ (.inr (.inl rfl))]; simp [c,X.symm]
  have hb : h (u b) = 2 := by rw [k _ (.inr (.inr rfl))]; simp [c,Z.symm,yz.symm]
  let f (t : A) : Fin 4 := if t = x then 2 else if t = y then 3 else if t = a then 0 else 1
  have fx : f x = 2 := by simp [f]
  have fy : f y = 3 := by simp [f,xy.symm]
  have fa : f a = 0 := by simp [f,xa.symm,ya.symm]
  have fb : f b = 1 := by simp [f,xb.symm,yb.symm,ab.symm]
  refine ⟨h,fun l => l = u b,f,r,fun {_} _ => d,?_,?_,?_,?_⟩
  · intro l n e
    rcases all l with rfl|rfl|rfl|rfl <;> rcases all n with rfl|rfl|rfl|rfl <;>
      first | rfl | simp [fx,fy,fa,fb] at e
  · intro l
    rcases all l with rfl|rfl|rfl|rfl <;> simp [fx,fy,fa,fb,← eq,hx,ha,hb]
  · intro l e
    rcases all l with rfl|rfl|rfl|rfl
    · exact (Z e).elim
    · exact (Y e).elim
    · exact (yz e).elim
    rw [fb]; decide
  intro l n e
  rcases only e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (fa.trans hx.symm)
  exact .inr ⟨rfl,fy⟩

end Flow
end Quartic.Six

