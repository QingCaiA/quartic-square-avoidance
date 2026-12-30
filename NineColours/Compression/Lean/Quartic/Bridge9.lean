-- Adapted from PAIR13 Bridge.lean.
import Quartic.Order9

namespace Quartic.Core
open Finset Fan Patch

/-- The original two quantifiers from Classification and Result, kept
under Core to avoid collisions when imported into the older project. -/
def Avoidable {V : Type} (g : V → V → Prop) :=
  ∃ (C : Type) (c : V → V → C), Proper g c ∧ Safe g c

variable {V : Type} {g r : V → V → Prop} {A : V → V → Prop} {x y : V} {q : ℕ}

theorem inherited (rg : Sub r g) (h : Avoidable g) : Avoidable r := by
  obtain ⟨C,c,p,z⟩ := h
  exact ⟨C,c,⟨fun e => p.sym (rg e),fun e f => p.inj (rg e) (rg f)⟩,
    fun _ _ _ _ e f k l => z (rg e) (rg f) (rg k) (rg l)⟩

variable [Fintype V]

theorem erase9 (uni : Unique g) (sr : Simple r) (rg : Sub r g) (off : ∀ a, ¬r x a)
    (ar : Sub A r) (test : Checked g r A) (hq : 9 ≤ q) :
    Free g q ↔ Free r q := by
  refine ⟨lower rg,?_⟩
  rintro ⟨c,p,z⟩
  obtain ⟨C,h,w,_⟩ := ordered uni sr rg off ar test p z hq
  exact ⟨C,h,w⟩

theorem pair9 (uni : Unique g) (sr : Simple r) (rg : Sub r g) (off : ∀ a, ¬r x a)
    (off' : ∀ a, ¬r y a) (ar : Sub A r) (test : Checked g r A) (hq : 9 ≤ q) :
    Free g q ↔ Free (dropAt (dropAt g x) y) q := by
  refine ⟨fun a => restrict (restrict a x) y,fun h => ?_⟩
  apply (erase9 uni sr rg off ar test hq).mpr
  apply lower _ h
  intro i j e
  exact ⟨⟨rg e,fun t => off j (t ▸ e),fun t => off i (t ▸ sr.2 _ _ e)⟩,
    fun t => off' j (t ▸ e),fun t => off' i (t ▸ sr.2 _ _ e)⟩

def Large (g : V → V → Prop) (x y : V) :=
  g x y ∧ 3 ≤ (along g x y).card ∧ 20 ≤ (angles g x).card + (angles g y).card

/-- The finite local check is a separate mathematical obligation. -/
def Atlas (g : V → V → Prop) :=
  ∀ h : V → V → Prop, Simple h → Sub h g → ∀ a b, Large h a b →
    ∃ r A, Simple r ∧ Sub r h ∧ (∀ v, ¬r a v) ∧ (∀ v, ¬r b v) ∧ Sub A r ∧ Checked h r A

def Tail (g r : V → V → Prop) :=
  Simple r ∧ Sub r g ∧ ∀ q, 9 ≤ q → (Free g q ↔ Free r q)

theorem descend (s : Simple g) (u : Unique g) (tested : Atlas g) :
    ∃ r, Tail g r ∧ ∀ a b, ¬ Large r a b := by
  classical
  let f (n : ℕ) := ∃ r, Tail g r ∧ (active r).card = n
  have has : ∃ n, f n := ⟨_,g,⟨s,fun {_ _} => id,fun _ _ => Iff.rfl⟩,rfl⟩
  obtain ⟨r,t,k⟩ := Nat.find_spec has
  have ur : Unique r := fun {_ _ _ _ _} ne a b c d e h =>
    u ne (t.2.1 a) (t.2.1 b) (t.2.1 c) (t.2.1 d) (t.2.1 e) (t.2.1 h)
  refine ⟨r,t,?_⟩
  intro a b l
  obtain ⟨r',A,sr,sub,off,_,ar,check⟩ := tested r t.1 t.2.1 a b l
  have next : Tail g r' :=
    ⟨sr,fun {_ _} h => t.2.1 (sub h),fun q hq =>
      (t.2.2 q hq).trans (erase9 ur sr sub off ar check hq)⟩
  have smaller : (active r').card < (active r).card := by
    apply card_lt_card
    refine ⟨?_,fun v => ?_⟩
    · intro i y'
      obtain ⟨j,h⟩ := act.mp y'
      exact act.mpr ⟨j,sub h⟩
    obtain ⟨j,h⟩ := act.mp (v (act.mpr ⟨b,l.1⟩))
    exact off j h
  rw [k] at smaller
  exact Nat.find_min has smaller ⟨r',next,rfl⟩

/-- The low-count theorem and the geometric coverage of the finite
certificates are explicit hypotheses, independent of the palette argument. -/
theorem finish9 (s : Simple g) (u : Unique g) (tested : Atlas g)
    (low : ∀ r, Simple r → Sub r g → (∀ a b, ¬ Large r a b) → Avoidable r → Free r 9)
    (av : Avoidable g) : Free g 9 := by
  obtain ⟨r,t,l⟩ := descend s u tested
  exact (t.2.2 9 le_rfl).mpr (low r t.1 t.2.1 l (inherited t.2.1 av))

end Quartic.Core
