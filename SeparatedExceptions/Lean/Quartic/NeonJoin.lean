import Quartic.NeonExact
import Mathlib.Data.Finset.Sum

namespace Quartic.Neon
open Finset Triple Sum
variable {U V W : Type} {g : V → V → Prop} {r : U → U → Prop}
  {x y z : V} {m n : ℕ}

def Connected (g : V → V → Prop) := ∀ x y, ∃ n, Steps g n x y

theorem concat (a : Steps g m x y) (b : Steps g n y z) : Steps g (m+n) x z := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; exact (show x = y from a) ▸ b
  | succ i ih =>
    obtain ⟨w,p,q⟩ := a
    rw [Nat.succ_add]
    exact ⟨w,p,ih q⟩

theorem backwards (s : Simple g) (a : Steps g m x y) : Steps g m y x := by
  induction m generalizing x with
  | zero => exact (show x = y from a).symm
  | succ i ih =>
    obtain ⟨w,p,q⟩ := a
    exact concat (ih q) (show Steps g 1 w x from ⟨x,s.2 _ _ p,rfl⟩)

theorem connectedBy (s : Simple g) (root : V) (f : V → ℕ)
    (desc : ∀ x, x ≠ root → ∃ y, g x y ∧ f y < f x) : Connected g := by
  have toRoot (i : ℕ) (u : V) (b : f u < i) : ∃ n, Steps g n u root := by
    induction i generalizing u with
    | zero => omega
    | succ k ih =>
      by_cases e : u = root
      · exact ⟨0,e⟩
      obtain ⟨v,j,d⟩ := desc u e
      obtain ⟨l,p⟩ := ih v (by omega)
      exact ⟨l+1,v,j,p⟩
  intro x y
  obtain ⟨i,h⟩ := toRoot _ x (Nat.lt_succ_self _)
  obtain ⟨j,k⟩ := toRoot _ y (Nat.lt_succ_self _)
  exact ⟨i+j,concat h (backwards s k)⟩

theorem liftSteps (f : V → U) (inc : ∀ x y, g x y → r (f x) (f y))
    (a : Steps g m x y) : Steps r m (f x) (f y) := by
  induction m generalizing x with
  | zero => exact congrArg f (show x = y from a)
  | succ i ih =>
    obtain ⟨w,p,q⟩ := a
    exact ⟨f w,inc _ _ p,ih q⟩

theorem height (f : V → ℕ) (step : ∀ x y, g x y → f y ≤ f x + 1)
    (a : Steps g m x y) : f y ≤ f x + m := by
  induction m generalizing x with
  | zero => rw [show x = y from a,Nat.add_zero]
  | succ i ih =>
    obtain ⟨w,p,q⟩ := a
    have := step _ _ p
    have := ih q
    omega

def Cap (g : V → V → Prop) (x : V) (k : ℕ) :=
  ∀ S : Finset V, (∀ y ∈ S, g x y) → S.card ≤ k

def Room (g : V → V → Prop) (c : V → V → Fin 6) (x : V) :=
  Cap g x 3 ∧ ∀ y, g x y → c x y ≠ 5

theorem roomByCount [Fintype V] [DecidableRel g] {c : V → V → Fin 6}
    (a : (univ.filter (g x)).card ≤ 3) (b : ∀ y, g x y → c x y ≠ 5) : Room g c x :=
  ⟨fun S h => (card_le_card (show S ⊆ univ.filter (g x) from
    fun _ i => mem_filter.mpr ⟨mem_univ _,h _ i⟩)).trans a,b⟩

/-- A piece comes with its outgoing port, its actual poor set and an explicit colouring. -/
structure Piece (V : Type) where
  g : V → V → Prop
  c : V → V → Fin 6
  tip : V
  marks : Finset V
  s : Simple g
  d : AtMost g 4
  conn : Connected g
  proper : Proper g c
  safe : Safe g c
  room : Room g c tip
  exactMarks : ∀ x, x ∈ marks ↔ Poor g x

namespace Piece
variable (A : Piece V) (B : Piece W) (b : W)

noncomputable def join : V ⊕ W → V ⊕ W → Prop :=
  Sum.elim (fun x => Sum.elim (A.g x) (fun y => x = A.tip ∧ y = b))
    (fun y => Sum.elim (fun x => x = A.tip ∧ y = b) (B.g y))

noncomputable def paint : V ⊕ W → V ⊕ W → Fin 6 :=
  Sum.elim (fun x => Sum.elim (A.c x) (fun _ => 5))
    (fun y => Sum.elim (fun _ => 5) (B.c y))

theorem simpleJoin : Simple (A.join B b) := by
  constructor
  · rintro (x|x)
    · exact A.s.1 x
    exact B.s.1 x
  rintro (x|x) (y|y) e
  · exact A.s.2 _ _ e
  · exact e
  · exact e
  exact B.s.2 _ _ e

theorem connectJoin : Connected (A.join B b) := by
  have root (z : V ⊕ W) : ∃ i, Steps (A.join B b) i z (inl A.tip) := by
    cases z with
    | inl x =>
      obtain ⟨i,k⟩ := A.conn x A.tip
      exact ⟨i,liftSteps inl (fun _ _ e => e) k⟩
    | inr y =>
      obtain ⟨i,k⟩ := B.conn y b
      exact ⟨i+1,concat (liftSteps inr (fun _ _ e => e) k)
        (show Steps (A.join B b) 1 (inr b) (inl A.tip) from ⟨inl A.tip,⟨rfl,rfl⟩,rfl⟩)⟩
  intro x y
  obtain ⟨i,h⟩ := root x
  obtain ⟨j,k⟩ := root y
  exact ⟨i+j,concat h (backwards (A.simpleJoin B b) k)⟩

theorem degreeJoin (h : Room B.g B.c b) : AtMost (A.join B b) 4 := by
  classical
  rintro (x|x) S k <;> rw [← card_toLeft_add_card_toRight]
  · have l : ∀ y ∈ S.toLeft, A.g x y := fun _ i => k _ (mem_toLeft.mp i)
    have r : ∀ y ∈ S.toRight, x = A.tip ∧ y = b := fun _ i => k _ (mem_toRight.mp i)
    by_cases e : x = A.tip
    · subst x
      have i := A.room.1 _ l
      have j : S.toRight.card ≤ 1 := card_le_one.mpr fun y p z q =>
        (r y p).2.trans (r z q).2.symm
      omega
    have m : S.toRight = ∅ := eq_empty_iff_forall_not_mem.mpr fun y p => e (r y p).1
    rw [m,card_empty,Nat.add_zero]
    exact A.d _ _ l
  have r : ∀ y ∈ S.toRight, B.g x y := fun _ i => k _ (mem_toRight.mp i)
  have l : ∀ y ∈ S.toLeft, y = A.tip ∧ x = b := fun _ i => k _ (mem_toLeft.mp i)
  by_cases e : x = b
  · subst x
    have i := h.1 _ r
    have j : S.toLeft.card ≤ 1 := card_le_one.mpr fun y p z q =>
      (l y p).1.trans (l z q).1.symm
    omega
  have m : S.toLeft = ∅ := eq_empty_iff_forall_not_mem.mpr fun y p => e (l y p).2
  rw [m,card_empty,Nat.zero_add]
  exact B.d _ _ r

theorem roomJoin (ne : B.tip ≠ b) : Room (A.join B b) (A.paint B) (inr B.tip) := by
  constructor
  · intro S k
    have h : S.toLeft = ∅ := eq_empty_iff_forall_not_mem.mpr fun _ p =>
      ne (show _ ∧ B.tip = b from k _ (mem_toLeft.mp p)).2
    rw [← card_toLeft_add_card_toRight,h,card_empty,Nat.zero_add]
    exact B.room.1 _ (fun _ i => k _ (mem_toRight.mp i))
  rintro (x|x) e
  · exact (ne (show x = A.tip ∧ B.tip = b from e).2).elim
  exact B.room.2 _ e

theorem properJoin (h : Room B.g B.c b) : Proper (A.join B b) (A.paint B) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact A.proper.sym e
    · rfl
    · rfl
    exact B.proper.sym e
  rintro (x|x) (y|y) (z|z) i j e <;> simp only [join,paint,Sum.elim_inl,Sum.elim_inr] at i j e
  · exact congrArg inl (A.proper.inj i j e)
  · obtain ⟨rfl,_⟩ := j
    exact (A.room.2 _ i e).elim
  · obtain ⟨rfl,_⟩ := i
    exact (A.room.2 _ j e.symm).elim
  · exact congrArg inr (i.2.trans j.2.symm)
  · exact congrArg inl (i.1.trans j.1.symm)
  · obtain ⟨_,rfl⟩ := i
    exact (h.2 _ j e.symm).elim
  · obtain ⟨_,rfl⟩ := j
    exact (h.2 _ i e).elim
  exact congrArg inr (B.proper.inj i j e)

theorem safeJoin : Safe (A.join B b) (A.paint B) := by
  rintro (x|x) (y|y) (z|z) (w|w) i j k l n m <;>
    simp only [join,paint,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact A.safe i j k l n m
  · obtain ⟨a2,b2⟩ := k
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (n rfl).elim
  · obtain ⟨a1,b1⟩ := j
    obtain ⟨a2,b2⟩ := k
    subst_vars
    exact (m rfl).elim
  · obtain ⟨a1,b1⟩ := j
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (A.s.1 _ i).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a1,b1⟩ := j
    subst_vars
    exact (n rfl).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a1,b1⟩ := j
    obtain ⟨a2,b2⟩ := k
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (n rfl).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a2,b2⟩ := k
    subst_vars
    exact (B.s.1 _ j).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (m rfl).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (m rfl).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a2,b2⟩ := k
    subst_vars
    exact (A.s.1 _ j).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a1,b1⟩ := j
    obtain ⟨a2,b2⟩ := k
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (n rfl).elim
  · obtain ⟨a0,b0⟩ := i
    obtain ⟨a1,b1⟩ := j
    subst_vars
    exact (n rfl).elim
  · obtain ⟨a1,b1⟩ := j
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (B.s.1 _ i).elim
  · obtain ⟨a1,b1⟩ := j
    obtain ⟨a2,b2⟩ := k
    subst_vars
    exact (m rfl).elim
  · obtain ⟨a2,b2⟩ := k
    obtain ⟨a3,b3⟩ := l
    subst_vars
    exact (n rfl).elim
  exact B.safe i j k l n m

end Piece
end Quartic.Neon
