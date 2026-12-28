import Quartic.SixLocal
namespace Quartic.Six.PinNine
open Finset Neon Triple
abbrev V := Fin 9

noncomputable def line (x : V) : ℕ :=
  if x.val = 0 then 16777792 else
  if x.val = 1 then 16777792 else
  if x.val = 2 then 2359305 else
  if x.val = 3 then 262153 else
  if x.val = 4 then 19136512 else
  if x.val = 5 then 19136512 else
  if x.val = 6 then 37440 else
  if x.val = 7 then 36928 else
  36873
noncomputable def digit (x y : V) : ℕ := line x / 8 ^ y.val % 8
def G (x y : V) : Prop := 0 < digit x y
noncomputable instance decG (x y : V) : Decidable (G x y) := by unfold G; infer_instance

def listed (x y : V) :=
  (x = 0 ∧ y = 2) ∨
  (x = 0 ∧ y = 3) ∨
  (x = 0 ∧ y = 8) ∨
  (x = 1 ∧ y = 2) ∨
  (x = 1 ∧ y = 3) ∨
  (x = 1 ∧ y = 8) ∨
  (x = 2 ∧ y = 6) ∨
  (x = 2 ∧ y = 7) ∨
  (x = 3 ∧ y = 6) ∨
  (x = 4 ∧ y = 6) ∨
  (x = 4 ∧ y = 7) ∨
  (x = 4 ∧ y = 8) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 5 ∧ y = 7) ∨
  (x = 5 ∧ y = 8)

theorem edges : ∀ x y, G x y ↔ listed x y ∨ listed y x := by unfold listed; decide +kernel

theorem simple : Simple G := by unfold Simple; decide +kernel

theorem degree : Degree G 4 := by
  have bound : ∀ x, (univ.filter (G x)).card ≤ 4 := by decide +kernel
  refine ⟨?_,8,univ.filter (G 8),fun _ i => (mem_filter.mp i).2,by decide +kernel⟩
  intro x S h
  exact (card_le_card (show S ⊆ univ.filter (G x) from
    fun y i => mem_filter.mpr ⟨mem_univ _,h y i⟩)).trans (bound x)

theorem poor : ∀ x, Poor G x ↔ x = 8 := by
  simp only [Poor,byCount]
  decide +kernel

theorem through : ∃ x y z, Quad G 8 x y z :=
  ⟨0,2,1,by constructor <;> decide +kernel⟩

theorem impossible : ¬Avoidable G := by
  rintro ⟨_,c,h,t⟩
  have i := Rows.transport (x := 0) (a := 1) (u := 2) (v := 3) (p := 8) (w := 6)
    simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
  have j := Rows.transport (x := 4) (a := 5) (u := 6) (v := 7) (p := 8) (w := 2)
    simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
  rw [h.sym (show G 6 2 by decide +kernel)] at j
  have clash {x y : V} (u : G 8 x) (v : G 8 y) (n : x ≠ y) (a : c 2 6 = c 8 x)
      (b : c 2 6 = c 8 y) : False := n (h.inj u v (a.symm.trans b))
  rcases i with l|l <;> rcases j with m|m <;>
    exact clash (by decide +kernel) (by decide +kernel) (by decide) l m

end Quartic.Six.PinNine

