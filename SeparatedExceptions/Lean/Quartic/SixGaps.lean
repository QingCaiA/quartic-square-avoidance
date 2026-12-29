import Quartic.SixAsk
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z i j a b d l : V}
  {r : Six.Rows g p} {c : Tint V} {f : V → Fin 6}

theorem missing {I : Type} (s : I → Fin 3 → Fin 6) (zero : ∀ X, ∃ i, s X i = 0) :
    ∃ B : I → I → Fin 6, (∀ X Y, B X Y = B Y X) ∧ (∀ X Y i, s X i ≠ B X Y) := by
  classical
  let M (X : I) := univ.image (s X)
  have size (X : I) : (M X).card ≤ 3 := card_image_le.trans (by simp)
  have has (X : I) : 0 ∈ M X := by
    obtain ⟨i,e⟩ := zero X
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  have ex (A : Finset (Fin 6)) : ∃ t : Fin 6, A.card < 6 → t ∉ A := by
    by_cases h : A.card < 6
    · obtain ⟨t,_,n⟩ := not_subset.mp (show ¬ univ ⊆ A from fun m =>
        (not_le_of_gt h) (by simpa using card_le_card m))
      exact ⟨_,fun _ => n⟩
    exact ⟨0,fun k => (h k).elim⟩
  choose B e using ex
  refine ⟨fun X Y => B (M X ∪ M Y),fun X Y => congrArg B (union_comm _ _),?_⟩
  intro X Y i w
  have l := size X
  have k := size Y
  have m := card_union_add_card_inter (M X) (M Y)
  have n : 0 < (M X ∩ M Y).card := card_pos.mpr ⟨0,mem_inter.mpr ⟨has _,has _⟩⟩
  exact e _ (by omega : (M X ∪ M Y).card < 6)
    (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,w⟩))

structure Draft (r : Six.Rows g p) (c : Tint V) (f : V → Fin 6) : Prop extends r.Requests c where
  join : ∀ ⦃x y⦄, y ∈ r.C x → x ∈ r.C y → c x y = c y x
  inj : ∀ ⦃x y z⦄, y ∈ r.C x → z ∈ r.C x → c x y = c x z → y = z
  diag : ∀ ⦃x y a b⦄, x ≠ y → r.C x = r.C y → a ∈ r.C x → b ∈ r.C x → a ≠ b →
    c x a = c y b ∨ c x b = c y a
  away : ∀ ⦃x y z⦄, y ∈ r.C x → r.Dart z x → c x y ≠ c z x
  onp : ∀ ⦃x⦄, p ∈ r.C x → c x p = f x
  pinj : ∀ ⦃x y⦄, g p x → g p y → f x = f y → x = y
  pmiss : ∀ ⦃x y⦄, r.Weak x → y ∈ r.C x → c x y ≠ f x
  close : ∀ ⦃x y a⦄, r.Weak x → r.Weak y → r.Dart x a → r.Inside y a →
    c x a = f y ∨ c y a = f x

theorem Draft.free [Fintype V] (s : r.Draft c f) (L : r.Latin)
    (eq : ∀ ⦃x⦄, r.Reg x → ∀ y, c x y = L.dye x y)
    (zero : ∀ X, ∃ i, L.rgb X i = 0) : Free g 6 := by
  classical
  obtain ⟨B,sym,ok⟩ := missing L.rgb zero
  let e (x y) := if w : ∃ i, r.Ask c x y i then Classical.choose w else B (r.U x) (r.U y)
  have req {x y i} (d : r.Gap x y) (k : r.Ask c x y i) : e x y = i := by
    have m : ∃ i, r.Ask c x y i := ⟨i,k⟩
    exact (dif_pos m).trans (s.toRequests.unique d (Classical.choose_spec m) k)
  suffices r.Rules c e f from this.finish
  refine ⟨s.join,s.inj,s.diag,s.away,?_,?_,?_,?_,?_,s.onp,s.pinj,s.pmiss,s.close⟩
  · intro x y o
    by_cases n : ∃ i, r.Ask c x y i
    · obtain ⟨i,d⟩ := n; rw [req o d,req o.rev (show r.Ask c y x i from Or.symm d)]
    have w : ¬∃ i, r.Ask c y x i := fun ⟨i,t⟩ => n ⟨i,Or.symm t⟩
    simp only [e,dif_neg n,dif_neg w,sym (r.U x) (r.U y)]
  · intro x y z l o
    by_cases n : ∃ i, r.Ask c x z i
    · obtain ⟨i,d⟩ := n; rw [req o d]; exact s.toRequests.away o d l
    simp only [e,dif_neg n,eq o.reg]
    exact ok _ _ _
  · intro x a b y o d i j
    by_cases n : ∃ t, r.Ask c x y t
    · obtain ⟨_,m⟩ := n
      exact .inl (s.toRequests.twice o d i j m)
    by_cases k : ∃ t, r.Ask c a b t
    · obtain ⟨_,m⟩ := k
      exact .inl ((s.inside i).trans ((s.toRequests.twice d o i.rev j.rev m).trans (s.inside j.rev)))
    right; simp only [e,dif_neg n,dif_neg k,i.eq,j.eq]
  · intro x a b y o i j w
    exact .inr (req o (.inl ⟨a,b,.inl ⟨i,j,w⟩,rfl⟩))
  intro x a b y o i j w
  by_cases n : c x a = c y b
  · exact .inl n
  exact .inr (req o (.inl ⟨a,b,.inr ⟨⟨i,j,w⟩,n⟩,rfl⟩))

end Quartic.Six.Rows

