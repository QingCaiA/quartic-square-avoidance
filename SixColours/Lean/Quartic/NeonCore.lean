import Quartic.NeonBlock
namespace Quartic.Neon.Core
open Finset
abbrev V := Fin 13

/-- Read the base 8 digit in column y. Zero is a nonedge, 1 to 6 are colours. -/
noncomputable def line (x : V) : ℕ :=
  if x.val = 0 then 274878013952 else
  if x.val = 1 then 46080 else
  if x.val = 2 then 100734464 else
  if x.val = 3 then 343597383889 else
  if x.val = 4 then 90 else
  if x.val = 5 then 139 else
  if x.val = 6 then 151934468096 else
  if x.val = 7 then 36104568832 else
  if x.val = 8 then 47378858368 else
  if x.val = 9 then 206186741760 else
  if x.val = 10 then 70516736 else
  if x.val = 11 then 92536832 else
  403180036
noncomputable def digit (x y : V) : ℕ := line x / 8 ^ y.val % 8
def G (x y : V) : Prop := 0 < digit x y
noncomputable instance decG (x y : V) : Decidable (G x y) := by unfold G; infer_instance
noncomputable def ink (x y : V) : Fin 6 := ⟨(digit x y - 1) % 6,Nat.mod_lt _ (by decide)⟩

def internal (x y : V) : Prop :=
  x.val < 12 ∧ x.val / 6 = y.val / 6 ∧ x.val % 6 < 3 ∧ 3 ≤ y.val % 6
def extra (x y : V) : Prop :=
  (x = 2 ∧ y = 8) ∨ (x = 12 ∧ (y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9))

theorem edges : ∀ x y, G x y ↔ internal x y ∨ internal y x ∨ extra x y ∨ extra y x := by
  unfold internal extra
  decide +kernel

theorem simple : Simple G := by unfold Simple; decide +kernel

theorem profile : ∀ x, (univ.filter (G x)).card =
    if x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 8 ∨ x = 9 ∨ x = 12 then 4 else 3 := by
  decide +kernel

theorem degree : Degree G 4 := by
  refine ⟨?_,0,univ.filter (G 0),fun _ i => (mem_filter.mp i).2,by rw [profile,if_pos (by decide)]⟩
  intro x S h
  have l : S ⊆ univ.filter (G x) := fun y i => mem_filter.mpr ⟨mem_univ _,h _ i⟩
  apply (card_le_card l).trans
  rw [profile]
  split <;> decide

theorem proper : Proper G ink := by constructor <;> decide +kernel

/-- Interleave incidence tests with quantifiers. Both diagonals are unrestricted. -/
theorem allSquares : ∀ x y, G x y → ∀ z, G y z → x ≠ z → ∀ w, G z w → G w x → y ≠ w →
    (internal x y ∨ internal y x) ∧ (ink x y = ink z w ∨ ink y z = ink w x) := by
  unfold internal
  decide +kernel

theorem safe : Safe G ink := fun x y z w i j k l n m => (allSquares x y i z j n w k l m).2

theorem six : Free G 6 := ⟨ink,proper,safe⟩

noncomputable def A0 := vec (0 : V) 1 2
noncomputable def B0 := vec (3 : V) 4 5
theorem grid0 : Grid G A0 B0 := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel

noncomputable def A1 := vec (6 : V) 7 8
noncomputable def B1 := vec (9 : V) 10 11
theorem grid1 : Grid G A1 B1 := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel

theorem noFive : ¬Free G 5 := by
  rintro ⟨f,h,t⟩
  obtain ⟨S,_,a,b⟩ := reserve simple h t grid0
  obtain ⟨T,_,d,e⟩ := reserve simple h t grid1
  have i : f 2 8 ∈ S := a 2 8 (by decide +kernel) (by decide +kernel)
  have j : f 8 2 ∈ T := d 2 2 (by decide +kernel) (by decide +kernel)
  have u := b 12 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have v := e 12 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ds : Disjoint S T := by
    rw [u,v]
    apply apart h <;> decide +kernel
  exact disjoint_left.mp ds i ((h.sym (show G 8 2 by decide +kernel)) ▸ j : f 2 8 ∈ T)

end Quartic.Neon.Core
