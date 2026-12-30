import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

namespace Quartic

variable {V C : Type}

structure Proper (g : V → V → Prop) (c : V → V → C) : Prop where
  sym : ∀ {x y}, g x y → c x y = c y x
  inj : ∀ {x y z}, g x y → g x z → c x y = c x z → y = z

def Safe (g : V → V → Prop) (c : V → V → C) : Prop :=
  ∀ ⦃x y z w⦄, g x y → g y z → g z w → g w x → x ≠ z → y ≠ w →
    c x y = c z w ∨ c y z = c w x

def Simple (g : V → V → Prop) := (∀ x, ¬ g x x) ∧ ∀ x y, g x y → g y x

def Free (g : V → V → Prop) (q : ℕ) :=
  ∃ c : V → V → Fin q, Proper g c ∧ Safe g c

def AtMost (g : V → V → Prop) (d : ℕ) :=
  ∀ x (S : Finset V), (∀ y ∈ S, g x y) → S.card ≤ d

def Degree (g : V → V → Prop) (d : ℕ) :=
  AtMost g d ∧ ∃ x, ∃ S : Finset V, (∀ y ∈ S, g x y) ∧ S.card = d

def Index (g : V → V → Prop) (d : ℕ) :=
  (∃ c : V → V → Fin d, Proper g c) ∧
  ∀ {q : ℕ} (c : V → V → Fin q), Proper g c → d ≤ q

def Forces (g : V → V → Prop) := ∀ (C : Type) (c : V → V → C), Proper g c → ¬ Safe g c

end Quartic
namespace Quartic

theorem degree_floor {V : Type} {g : V → V → Prop} {d q : ℕ}
    (h : Degree g d) {c : V → V → Fin q} (p : Proper g c) : d ≤ q := by
  obtain ⟨_,x,S,H,rfl⟩ := h
  have hi : Function.Injective (fun y : ↥S => c x y.val) :=
    fun a b h => Subtype.ext (p.inj (H _ a.property) (H _ b.property) h)
  simpa using Fintype.card_le_of_injective _ hi

end Quartic
