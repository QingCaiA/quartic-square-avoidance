import Quartic.Hall
import Mathlib.Algebra.Ring.Nat
import Quartic.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Quartic
open Finset

variable {E X : Type}

def Thin (r : X → Finset E) : Prop :=
  ∀ e x y z, e ∈ r x → e ∈ r y → e ∈ r z → x = y ∨ x = z ∨ y = z

theorem card_two_of_triples (t : Finset E)
    (h : ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x = y ∨ x = z ∨ y = z) : t.card ≤ 2 := by
  classical
  by_cases ht : t.card ≤ 1
  · omega
  rw [card_le_one] at ht
  push_neg at ht
  obtain ⟨x,hx,y,hy,ne⟩ := ht
  refine le_trans (card_le_card (t := {x,y}) ?_) card_le_two
  intro z hz
  simpa only [mem_insert, mem_singleton, eq_comm (a := z)] using (h x hx y hy z hz).resolve_left ne

/-- Assign each doubly used edge to one of its links, never assigning two
different edges to the same link. This orients the paths and cycles. -/
theorem owners [Fintype X] [Fintype E] (r : X → Finset E)
    (size : ∀ l, (r l).card = 2) (thin : Thin r) :
    ∃ own : E → X → Prop,
      (∀ e x y, x ≠ y → e ∈ r x → e ∈ r y → own e x ∨ own e y) ∧
      (∀ e f x, own e x → own f x → e = f) := by
  classical
  have natmul (a b : ℕ) : a • b = a*b := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul, ih, Nat.succ_mul]
  let N (e : E) := univ.filter (fun x => e ∈ r x)
  have mem (e x) : x ∈ N e ↔ e ∈ r x := by simp [N]
  let D := {e : E // (N e).card = 2}
  let t (e : D) := N e.val
  have hall (s : Finset D) : s.card ≤ (s.biUnion t).card := by
    let u := s.biUnion t
    let w (a : D) (x : X) := if x ∈ t a then 1 else 0
    have row (a : D) (ha : a ∈ s) : ∑ x ∈ u, w a x = 2 := by
      have he : u.filter (fun x => x ∈ t a) = t a := by
        ext x
        exact ⟨fun h => (mem_filter.mp h).2,fun h =>
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h⟩,h⟩⟩
      simp only [w, ← sum_filter, he, sum_const, natmul, mul_one]
      exact a.property
    have col (x : X) (_ : x ∈ u) : ∑ a ∈ s, w a x ≤ 2 := by
      simp only [w, ← sum_filter, sum_const, natmul, mul_one]
      rw [← size x]
      exact card_le_card_of_injOn (fun a : D => a.val)
        (fun a h => (mem _ _).mp (mem_filter.mp h).2) Subtype.val_injective.injOn
    have h := sum_le_sum col
    rw [sum_comm, sum_congr rfl row] at h
    simp only [sum_const, natmul] at h
    change s.card ≤ u.card
    omega
  obtain ⟨f,hi,hf⟩ := (finite_hall t).mp hall
  refine ⟨fun e x => ∃ a : D, a.val = e ∧ f a = x, ?_, ?_⟩
  · intro e x y ne ex ey
    have he : N e = {x,y} := by
      ext z
      rw [mem,mem_insert,mem_singleton]
      constructor
      · intro ez
        exact (thin _ _ _ _ ez ex ey).elim Or.inl fun h => Or.inr (h.resolve_right ne)
      · rintro (rfl|rfl) <;> assumption
    let a : D := ⟨e, by rw [he,card_pair ne]⟩
    have ha : f a ∈ N e := hf a
    rw [he,mem_insert,mem_singleton] at ha
    exact ha.imp (fun h => ⟨a,rfl,h⟩) (fun h => ⟨a,rfl,h⟩)
  · rintro e d x ⟨a,rfl,rfl⟩ ⟨b,rfl,h⟩
    exact congrArg Subtype.val (hi h.symm)

end Quartic
