import Quartic.Critical

namespace Quartic

open Finset

variable {V : Type} {g r : V → V → Prop} {n : ℕ}

def LowAt (g : V → V → Prop) (x : V) :=
  ∀ S : Finset V, (∀ y ∈ S, g x y) → S.card ≤ 3

def SeparatedFour (g : V → V → Prop) :=
  ∀ ⦃x y⦄, g x y → LowAt g x ∨ LowAt g y

/-- n steps, n+1 rungs. No induced-subgraph condition. -/
structure Strip (g : V → V → Prop) (n : ℕ) where
  v : ℤ → Bool → V
  inj : ∀ {i j : ℤ} {b c}, 0 ≤ i → i ≤ n → 0 ≤ j → j ≤ n →
    v i b = v j c → i = j ∧ b = c
  rung : ∀ i : ℤ, 0 ≤ i → i ≤ n → g (v i false) (v i true)
  rail : ∀ i : ℤ, 0 ≤ i → i < n → ∀ b, g (v i b) (v (i+1) b)

def Calm (L : Strip g n) :=
  ∀ (i : ℤ), 0 < i → i < n → ∀ b x, g (L.v i b) x → LowAt g (L.v i b) ∨ LowAt g x

theorem LowAt.mono {x : V} (s : Below r g) (u : LowAt g x) : LowAt r x :=
  fun S a => u S (fun y m => s (a y m))

theorem SeparatedFour.mono (s : Below r g) (u : SeparatedFour g) : SeparatedFour r :=
  fun {_ _} e => (u (s e)).imp (LowAt.mono s) (LowAt.mono s)

theorem three_full {a b c x y : V} (l : LowAt g x)
    (u : g x a) (v : g x b) (w : g x c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : g x y) : y = a ∨ y = b ∨ y = c := by
  classical
  have s : ({a,b,c} : Finset V) = insert y {a,b,c} := by
    refine eq_of_subset_of_card_le (subset_insert _ _) ?_
    rw [show ({a,b,c} : Finset V).card = 3 by simp [ab,ac,bc]]
    apply l
    intro z m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have h : y ∈ ({a,b,c} : Finset V) := s.symm ▸ (mem_insert_self _ _ : y ∈ insert y {a,b,c})
  simpa using h

namespace Strip
variable (L : Strip g n) {i j k : ℤ} {b c d : Bool} {x y : V}

def Site (n : ℕ) (i : ℤ) := 0 < i ∧ i < n

def Near (i : ℤ) (b : Bool) (j : ℤ) (c : Bool) :=
  (j = i ∧ c ≠ b) ∨ ((j = i-1 ∨ j = i+1) ∧ c = b)

theorem Near.sym (u : Near i b j c) : Near j c i b := by
  rcases u with ⟨rfl,h⟩|⟨h,rfl⟩
  · exact .inl ⟨rfl,Ne.symm h⟩
  exact .inr ⟨by omega,rfl⟩

def Extra (i : ℤ) (b : Bool) (x : V) :=
  g (L.v i b) x ∧ x ≠ L.v (i-1) b ∧ x ≠ L.v (i+1) b ∧ x ≠ L.v i (!b)

def Tag (i : ℤ) (x : V) := ∃ b, L.Extra i b x

theorem cross (s : Simple g) (t : Site n i) (b : Bool) : g (L.v i b) (L.v i (!b)) := by
  have e := L.rung i (by unfold Site at t; omega) (by unfold Site at t; omega)
  cases b
  · exact e
  exact s.2 _ _ e

theorem basic (s : Simple g) (t : Site n i) (e : Near i b j c) : g (L.v i b) (L.v j c) := by
  have ti := t.1
  have tj := t.2
  rcases e with ⟨rfl,h⟩|⟨h,hc⟩
  · rw [show c = !b by cases c <;> cases b <;> first | rfl | contradiction]
    exact L.cross s t b
  subst c
  rcases h with rfl|rfl
  · have a := L.rail (i-1) (by omega) (by omega) b
    rw [Int.sub_add_cancel] at a
    exact s.2 _ _ a
  exact L.rail i (by omega) (by omega) b

theorem neigh (e : g (L.v i b) x) :
    L.Extra i b x ∨ ∃ j c, Near i b j c ∧ x = L.v j c := by
  by_cases a : x = L.v (i-1) b
  · exact .inr ⟨_,_,.inr ⟨.inl rfl,rfl⟩,a⟩
  by_cases h : x = L.v (i+1) b
  · exact .inr ⟨_,_,.inr ⟨.inr rfl,rfl⟩,h⟩
  by_cases u : x = L.v i (!b)
  · exact .inr ⟨_,_,.inl ⟨rfl,by cases b <;> decide⟩,u⟩
  exact .inl ⟨e,a,h,u⟩

theorem ordinary (e : L.Extra i b x) (t : Near i b j c) : x ≠ L.v j c := by
  rcases t with ⟨rfl,h⟩|⟨a,rfl⟩
  · rw [show c = !b by cases c <;> cases b <;> first | rfl | contradiction]
    exact e.2.2.2
  rcases a with rfl|rfl
  · exact e.2.1
  exact e.2.2.1

theorem distinct (t : Site n i) {b : Bool} :
    L.v (i-1) b ≠ L.v (i+1) b ∧ L.v (i-1) b ≠ L.v i (!b) ∧
    L.v (i+1) b ≠ L.v i (!b) := by
  obtain ⟨_,_⟩ := t
  refine ⟨?_,?_,?_⟩ <;> intro e <;>
    have a := (L.inj (by omega) (by omega) (by omega) (by omega) e).1 <;> omega

theorem high (s : Simple g) (t : Site n i) (e : L.Extra i b x) : ¬ LowAt g (L.v i b) := by
  intro l
  obtain ⟨u,v,w⟩ := L.distinct (b := b) t
  have a := three_full l
    (L.basic s t (Near.sym (show Near (i-1) b i b from .inr ⟨.inr (by omega),rfl⟩)))
    (L.basic s t (show Near i b (i+1) b from .inr ⟨.inr rfl,rfl⟩))
    (L.cross s t b) u v w e.1
  exact e.2.2.2 ((a.resolve_left e.2.1).resolve_left e.2.2.1)

theorem low (s : Simple g) (a : Calm L) (t : Site n i) (e : L.Extra i b x) : LowAt g x :=
  (a i t.1 t.2 b _ e.1).resolve_left (L.high s t e)

theorem unique (s : Simple g) (a : Calm L) (h : AtMost g 4) (t : Site n i)
    (e : L.Extra i b x) (f : L.Extra i c y) : b = c ∧ x = y := by
  classical
  have bc : b = c := by
    by_contra z
    exact L.high s t f ((a i t.1 t.2 b _ (L.basic s t
      (show Near i b i c from .inl ⟨rfl,Ne.symm z⟩))).resolve_left (L.high s t e))
  subst c
  obtain ⟨u,v,w⟩ := L.distinct (b := b) t
  have m : ({x,L.v (i-1) b,L.v (i+1) b,L.v i (!b)} : Finset V).card = 4 := by
    simp [u,v,w,e.2.1,e.2.2.1,e.2.2.2]
  have p : y ∈ ({x,L.v (i-1) b,L.v (i+1) b,L.v i (!b)} : Finset V) := by
    apply (insert_eq_self).mp
    symm
    refine eq_of_subset_of_card_le (subset_insert _ _) ?_
    rw [m]
    apply h (L.v i b)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact f.1
    · exact e.1
    · exact L.basic s t (.inr ⟨.inl rfl,rfl⟩)
    · exact L.basic s t (.inr ⟨.inr rfl,rfl⟩)
    exact L.cross s t _
  simp only [mem_insert,mem_singleton, f.2.1, f.2.2.1, f.2.2.2, or_false] at p
  exact ⟨rfl,p.symm⟩

theorem outside (s : Simple g) (a : Calm L) (t : Site n i) (r : Site n j)
    (e : L.Extra i b x) : x ≠ L.v j c := by
  rintro rfl
  rcases L.neigh (s.2 _ _ e.1) with f|⟨k,d,h,w⟩
  · exact L.high s r f (L.low s a t e)
  unfold Site at t r
  unfold Near at h
  obtain ⟨rfl,rfl⟩ := L.inj (by omega) (by omega) (by omega) (by omega) w
  exact L.ordinary e (Near.sym h) rfl

theorem straight (s : Simple g) (a : Calm L) (t : Site n i) (r : Site n j)
    (e : g (L.v i b) (L.v j c)) : Near i b j c := by
  rcases L.neigh e with f|⟨k,d,h,w⟩
  · exact (L.outside s a t r f rfl).elim
  unfold Site at t r
  unfold Near at h
  obtain ⟨rfl,rfl⟩ := L.inj (by omega) (by omega) (by omega) (by omega) w
  exact h

end Strip
end Quartic
