import Quartic.NeonSeed
import Quartic.NeonJoin
namespace Quartic.Neon
open Finset B1 B1.Blocks B1.Blocks.Scheme

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {r : Blocks g} {k : V → Fin 3} {t : V → V → Fin 3}
  {p : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}
  {x y z w : V} {X Y : UnitId V} {u : Fin 3}

def Touch (g : V → V → Prop) (c : V → V → Fin 5) (x : V) : Set (Fin 5) :=
  {i | ∃ y, g x y ∧ c x y = i}

theorem high_ne (j : Fin 3) : high j ≠ 1 := by revert j; decide

theorem atCap (r : Blocks g) (h : Cap g x 3) (e : g x y) : y ∈ r.C x := by
  by_contra out
  have j := h (insert y (r.C x)) (by
    intro a m
    rcases mem_insert.mp m with rfl|m
    · exact e
    exact r.edge m)
  rw [card_insert_of_not_mem out,r.size] at j
  omega

theorem covers (s : r.Scheme k t p q) (x : V) (a : Fin 3) :
    dye (p (r.U x)) (k x) a ∈ Touch g (ink r k t p q) x := by
  have inj : Set.InjOn (t x) ↑(r.C x) := fun _ i _ j e => s.lab.col i j e
  have all : (r.C x).image (t x) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin,card_image_iff.mpr inj,r.size])
  obtain ⟨y,i,e⟩ := mem_image.mp (show a ∈ (r.C x).image (t x) by rw [all]; exact mem_univ _)
  exact ⟨y,r.edge i,by rw [common q i,e]⟩

theorem touches (s : r.Scheme k t p q) (x : V) :
    high (p (r.U x)) ∈ Touch g (ink r k t p q) x ∧ 1 ∈ Touch g (ink r k t p q) x := by
  have all : ∀ j i : Fin 3, (∃ l, dye j i l = high j) ∧ (∃ l, dye j i l = 1) := by decide
  obtain ⟨⟨l,a⟩,⟨m,b⟩⟩ := all (p (r.U x)) (k x)
  exact ⟨a ▸ covers s x l,b ▸ covers s x m⟩

theorem distinguish (s : r.Scheme k t p q) (h : Cap g y 3) (e : p (r.U x) ≠ p (r.U y)) :
    Touch g (ink r k t p q) x ≠ Touch g (ink r k t p q) y := by
  intro eq
  have i := (touches s x).1
  rw [eq] at i
  obtain ⟨w,a,l⟩ := i
  rw [common q (atCap r h a)] at l
  exact dye_diff _ _ e.symm _ _ l

theorem oneInternal (s : r.Scheme k t p q) (h : ink r k t p q x y = 1) : r.U x = r.U y := by
  have marked {x y} (e : ink r k t p q x y = 1) : y ∈ r.C x := by
    by_contra m
    obtain ⟨j,_,i⟩ := s.spare_dye m
    exact high_ne j (i.symm.trans e)
  have i := marked h
  have j := marked ((s.sym y x).trans h)
  by_cases e : r.C y = r.D x
  · exact r.oppU e
  have a : r.Outer x y := ⟨i,e⟩
  rw [common q i,s.lab.pin (show r.Center x from ⟨y,a,j⟩),s.lab.over a] at h
  exact (by decide : ∀ l, dye l 1 2 ≠ 1) _ h |>.elim

noncomputable def changeOne (X : UnitId V) (u : Fin 3) (Z : UnitId V) (i : Fin 5) :=
  if Z = X ∧ i = 1 then high u else i

noncomputable def changed (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (p : UnitId V → Fin 3) (q : UnitId V → UnitId V → Fin 3) (X : UnitId V) (u : Fin 3)
    (x y : V) := changeOne X u (r.U x) (ink r k t p q x y)

variable (s : r.Scheme k t p q)
include s

theorem changeSym (X : UnitId V) (u : Fin 3) (x y : V) :
    changed r k t p q X u x y = changed r k t p q X u y x := by
  unfold changed
  rw [s.sym x y]
  by_cases e : ink r k t p q y x = 1
  · rw [oneInternal s e]
  simp [changeOne,e]

theorem changeProper (absent : ∀ x, r.U x = X → ∀ y, g x y → ink r k t p q x y ≠ high u) :
    Proper g (changed r k t p q X u) := by
  refine ⟨fun {_ _} _ => changeSym s X u _ _,?_⟩
  intro x y z i j e
  apply s.proper.inj i j
  unfold changed changeOne at e
  split at e <;> rename_i a <;> split at e <;> rename_i b
  · exact a.2.trans b.2.symm
  · exact (absent _ a.1 _ j e.symm).elim
  · exact (absent _ b.1 _ i e).elim
  exact e

theorem changeSafe (X : UnitId V) (u : Fin 3) : Safe g (changed r k t p q X u) := by
  let f := changed r k t p q X u
  have diag {x y z w} (l : Quad g x y z w) (i : r.C x = r.C z) :
      f x y = f z w ∨ f y z = f w x := by
    rcases s.diagonal l i with e|e
    · left
      unfold f changed
      rw [e,r.sameU i]
    right
    change changed _ _ _ _ _ _ _ _ _ = changed _ _ _ _ _ _ _ _ _
    rw [changeSym s X u y z,changeSym s X u w x]
    rw [s.sym y z,s.sym w x] at e
    unfold changed
    rw [e,r.sameU i]
  have bare {x y z w} (l : r.Bare x y z w) (m : r.Blank w x) : f y z = f w x := by
    unfold f changed
    rw [s.viaGap l m,blank m]
    simp [changeOne,high_ne]
  intro a b c d i j l m n o
  have cycle : Quad g a b c d := ⟨i,j,l,m,n,o⟩
  by_cases left : r.C a = r.C c
  · exact diag cycle left
  by_cases right : r.C b = r.C d
  · exact (diag cycle.rot right).symm.imp_left Eq.symm
  have v : r.Bare a b c d := ⟨cycle,left,right⟩
  rcases v.needGap with e|e|e|e
  · exact .inl (bare v.rot e).symm
  · exact .inr (bare v.rot.rot e).symm
  · exact .inl (bare v.rot.rot.rot e)
  exact .inr (bare v e)

end Quartic.Neon
