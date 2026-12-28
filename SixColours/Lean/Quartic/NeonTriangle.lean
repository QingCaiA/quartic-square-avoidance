import Quartic.NeonBlock
namespace Quartic.Neon.Triangle
open Finset
abbrev V := Fin 21

/-- Read the base 8 digit in column y. Zero is a nonedge, 1 to 6 are colours. -/
noncomputable def line (x : V) : ℕ :=
  if x.val = 0 then 72057594038034944 else
  if x.val = 1 then 4611686018427433984 else
  if x.val = 2 then 71168 else
  if x.val = 3 then 90071992547410129 else
  if x.val = 4 then 5764607523034234970 else
  if x.val = 5 then 139 else
  if x.val = 6 then 864691176102428672 else
  if x.val = 7 then 18014430184865792 else
  if x.val = 8 then 38252052480 else
  if x.val = 9 then 144115188168916992 else
  if x.val = 10 then 36028797080829952 else
  if x.val = 11 then 74711040 else
  if x.val = 12 then 2309959580748087296 else
  if x.val = 13 then 444097144505237504 else
  if x.val = 14 then 14953358137753600 else
  if x.val = 15 then 3458772553999319040 else
  if x.val = 16 then 576483704608653312 else
  if x.val = 17 then 29205777612800 else
  if x.val = 18 then 2149583364 else
  if x.val = 19 then 1127549310074880 else
  105690555240480
noncomputable def digit (x y : V) : ℕ := line x / 8 ^ y.val % 8
def G (x y : V) : Prop := 0 < digit x y
noncomputable instance decG (x y : V) : Decidable (G x y) := by unfold G; infer_instance
noncomputable def ink (x y : V) : Fin 6 := ⟨(digit x y - 1) % 6,Nat.mod_lt _ (by decide)⟩

def internal (x y : V) : Prop :=
  x.val < 18 ∧ x.val / 6 = y.val / 6 ∧ x.val % 6 < 3 ∧ 3 ≤ y.val % 6
def extra (x y : V) : Prop :=
  (x = 18 ∧ (y = 0 ∨ y = 3 ∨ y = 7 ∨ y = 10)) ∨
  (x = 19 ∧ (y = 6 ∨ y = 9 ∨ y = 13 ∨ y = 16)) ∨
  (x = 20 ∧ (y = 12 ∨ y = 15 ∨ y = 1 ∨ y = 4))

theorem edges : ∀ x y, G x y ↔ internal x y ∨ internal y x ∨ extra x y ∨ extra y x := by
  unfold internal extra
  decide +kernel

theorem simple : Simple G := by unfold Simple; decide +kernel

theorem profile : ∀ x, (univ.filter (G x)).card =
    if x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 12 ∨ x = 13 ∨ x = 15 ∨ x = 16 ∨ x = 18 ∨ x = 19 ∨ x = 20 then 4 else 3 := by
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

noncomputable def A2 := vec (12 : V) 13 14
noncomputable def B2 := vec (15 : V) 16 17
theorem grid2 : Grid G A2 B2 := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel

theorem noFive : ¬Free G 5 := by
  rintro ⟨f,h,t⟩
  obtain ⟨S,a,_,u⟩ := reserve simple h t grid0
  obtain ⟨T,b,_,v⟩ := reserve simple h t grid1
  obtain ⟨D,d,_,w⟩ := reserve simple h t grid2
  apply noTriangle a b d
  · rw [u 18 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
        v 18 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    apply apart h <;> decide +kernel
  · rw [v 19 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
        w 19 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    apply apart h <;> decide +kernel
  rw [w 20 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      u 20 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  apply apart h <;> decide +kernel

end Quartic.Neon.Triangle
