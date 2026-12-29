import Quartic.PackResult
namespace Quartic.Pack.Eight
open Finset B1 Triple Six Neon
abbrev V := Fin 8
def G (x y : V) := ((x.val < 4 ∧ y.val ≥ 4) ∨ (y.val < 4 ∧ x.val ≥ 4)) ∧
  (x.val % 4 ≠ y.val % 4 ∨ x.val % 4 = 0)
noncomputable instance decG (x y) : Decidable (G x y) := by unfold G; infer_instance
theorem simple : Simple G := by unfold Simple; decide +kernel
theorem degree : AtMost G 4 := by
  have m : ∀ x, (univ.filter (G x)).card ≤ 4 := by decide +kernel
  exact fun x S k => (card_le_card (show S ⊆ univ.filter (G x) from
    fun _ i => mem_filter.mpr ⟨mem_univ _,k _ i⟩)).trans (m x)
theorem rich : AllPoles G := by
  unfold AllPoles; simp only [byCount]; decide +kernel
theorem spaced : Spaced G 5 := fun a _ m => (m (rich a)).elim
theorem stable : Stable G := by
  intro x
  obtain ⟨y,d,i,j,k,a,b,c,h,l,n⟩ := rich x
  have keep (z) : ¬Poor G z := fun p => p (rich z)
  exact ⟨⟨y,keep _⟩,fun e => d (congrArg Subtype.val e),⟨i,keep _⟩,⟨j,keep _⟩,⟨k,keep _⟩,
    ⟨a.1,a.2⟩,⟨b.1,b.2⟩,⟨c.1,c.2⟩,fun e => h (congrArg Subtype.val e),
    fun e => l (congrArg Subtype.val e),fun e => n (congrArg Subtype.val e)⟩
theorem no : ¬Avoidable G := by
  apply mt neg_forces.mpr
  exact not_not.mpr (overlap (x := 0) (y := 1) (z := 2) (a := 4) (b := 7) (u := 6) (v := 5)
    simple (by decide) (by decide) (by decide) (by unfold Common; decide)
    (by unfold Common; decide) (by unfold Common; decide) (by unfold Common; decide)
    (by unfold Common; decide) (by unfold Common; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))
noncomputable def line (k : Fin 64) : ℕ :=
  if k.val = 1 then 562298880 else
  if k.val = 2 then 553684992 else
  if k.val = 3 then 626688 else
  if k.val = 4 then 612384768 else
  if k.val = 5 then 33656832 else
  if k.val = 6 then 109133824 else
  if k.val = 7 then 100732928 else
  if k.val = 10 then 150995172 else
  if k.val = 11 then 852196 else
  if k.val = 12 then 134480016 else
  if k.val = 13 then 33620112 else
  if k.val = 14 then 34144388 else
  if k.val = 15 then 302579748 else
  if k.val = 19 then 13028 else
  if k.val = 20 then 603996304 else
  if k.val = 21 then 33563024 else
  if k.val = 22 then 33554820 else
  if k.val = 23 then 301990180 else
  if k.val = 28 then 278672 else
  if k.val = 29 then 4333968 else
  if k.val = 30 then 4325764 else
  if k.val = 31 then 131364 else
  if k.val = 37 then 545263680 else
  if k.val = 38 then 142868544 else
  if k.val = 39 then 604504080 else
  if k.val = 46 then 50495808 else
  if k.val = 47 then 33759504 else
  if k.val = 55 then 51184132 else
  0
noncomputable def ink (i j x y : V) : Fin 4 :=
  ⟨(line ⟨8*i.val+j.val,by omega⟩ / 4 ^ (4*min x.val y.val + max x.val y.val - 4)) % 4,
   Nat.mod_lt _ (by decide)⟩
def del (i j x y : V) := x ≠ i ∧ y ≠ i ∧ x ≠ j ∧ y ≠ j ∧ G x y
noncomputable instance decD (i j x y) : Decidable (del i j x y) := by unfold del; infer_instance

set_option maxHeartbeats 6000000 in
theorem check : ∀ i j, i < j → Free (del i j) 4 := by
  have a : ∀ i j, i < j → ∀ x y, del i j x y → ink i j x y = ink i j y x := by decide +kernel
  have b : ∀ i j, i < j → ∀ x y, del i j x y → ∀ z, del i j x z →
      ink i j x y = ink i j x z → y = z := by decide +kernel
  have c : ∀ i j, i < j → ∀ x y, del i j x y → ∀ z, del i j y z → x ≠ z →
      ∀ w, del i j z w → del i j w x → y ≠ w →
      ink i j x y = ink i j z w ∨ ink i j y z = ink i j w x := by decide +kernel
  exact fun i j e => ⟨ink i j,⟨fun {_ _} => a i j e _ _,fun {_ _ _} t => b i j e _ _ t _⟩,
    fun x y z w t l r s u v => c i j e x y t z l u w r s v⟩

theorem sixLocal : Local G 6 := by
  intro S m
  have h : 1 < ((univ : Finset V) \ S).card := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨x,a,y,b,n⟩ := one_lt_card.mp h
  have take {i j : V} (p : i ∉ S) (q : j ∉ S) (d : i < j) : Avoidable (scope G S) := by
    apply Free.possible (q := 4)
    apply shrink _ (check i j d)
    exact fun {_ _} t => ⟨fun e => p (e ▸ t.1),fun e => p (e ▸ t.2.1),
      fun e => q (e ▸ t.1),fun e => q (e ▸ t.2.1),t.2.2⟩
  rcases lt_or_gt_of_ne n with e|e
  · exact take (mem_sdiff.mp a).2 (mem_sdiff.mp b).2 e
  exact take (mem_sdiff.mp b).2 (mem_sdiff.mp a).2 e
end Quartic.Pack.Eight
