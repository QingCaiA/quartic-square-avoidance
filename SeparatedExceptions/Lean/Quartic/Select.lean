import Quartic.Owner

namespace Quartic
open Finset
variable {X E : Type}

def Meet (r : X → Finset E) (x y : X) := x ≠ y ∧ ∃ e, e ∈ r x ∧ e ∈ r y

/-- Rank decreases with time. If a later neighbour survives, there was a
different available neighbour that was rejected instead. -/
def Schedule (r : X → Finset E) (m : X → X) (o : E → X → Prop)
    (s : Finset X) (k : X → ℕ) :=
  (∀ x, k x ≤ s.card) ∧
  (∀ x, x ∉ s → k x = 0) ∧
  (∀ x ∈ s, (0 < k x ↔ k (m x) = 0)) ∧
  (∀ x y, 0 < k x → 0 < k y → k x = k y → x = y) ∧
  (∀ x y e, 0 < k y → k y < k x → e ∈ r x → e ∈ r y →
    o e y ∧ ∃ z ∈ s, Meet r x z ∧ z ≠ y ∧ k z = 0)

theorem plan (r : X → Finset E) (m : X → X) (inv : Function.Involutive m)
    (neq : ∀ x, x ≠ m x) (o : E → X → Prop)
    (cov : ∀ e x y, x ≠ y → e ∈ r x → e ∈ r y → o e x ∨ o e y)
    (uniq : ∀ e f x, o e x → o f x → e = f)
    (thin : Thin r) (s : Finset X) (cl : ∀ x ∈ s, m x ∈ s) :
    ∀ a, a ∈ s → ∃ k, Schedule r m o s k ∧ k a = s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha
    let t := (s.erase a).erase (m a)
    have sub : t ⊂ s := ssubset_iff_of_subset (show t ⊆ s from
      fun _ h => mem_of_mem_erase (mem_of_mem_erase h)) |>.mpr
        ⟨a,ha,fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl⟩
    have part (x) : x ∈ t ↔ x ∈ s ∧ x ≠ a ∧ x ≠ m a := by
      simp only [t,mem_erase]
      tauto
    have ct : ∀ x ∈ t, m x ∈ t := by
      intro x hx
      obtain ⟨h,b,c⟩ := (part x).mp hx
      exact (part _).mpr ⟨cl _ h, fun he => c ((inv x).symm.trans (congrArg m he)),
        fun he => b (inv.injective he)⟩
    let P (b : X) := b ∈ t ∧ Meet r a b
    let F (b : X) := P b ∧ ∃ e, e ∈ r a ∧ e ∈ r b ∧ o e a
    have rest : ∃ k, Schedule r m o t k ∧
        ((∃ b, P b) → ∃ b, P b ∧ k b = 0 ∧ ((∃ z, F z) → F b)) := by
      by_cases h : ∃ b, P b
      · have pick : ∃ b, P b ∧ ((∃ z, F z) → F b) := by
          by_cases f : ∃ z, F z
          · obtain ⟨z,hz⟩ := f
            exact ⟨z,hz.1,fun _ => hz⟩
          obtain ⟨z,hz⟩ := h
          exact ⟨z,hz,fun g => (f g).elim⟩
        obtain ⟨b,hb,prio⟩ := pick
        obtain ⟨k,hk,he⟩ := ih t sub ct (m b) (ct _ hb.1)
        have hb0 := card_pos.mpr (show t.Nonempty from ⟨b,hb.1⟩)
        have h0 := (hk.2.2.1 _ (ct _ hb.1)).mp (he.symm ▸ hb0)
        rw [inv b] at h0
        exact ⟨k,hk,fun _ => ⟨b,hb,h0,prio⟩⟩
      by_cases he : t.Nonempty
      · obtain ⟨x,hx⟩ := he
        obtain ⟨k,hk,_⟩ := ih t sub ct x hx
        exact ⟨k,hk,fun u => (h u).elim⟩
      have em : ∀ x, x ∉ t := fun x hx => he ⟨x,hx⟩
      exact ⟨fun _ => 0,⟨fun _ => Nat.zero_le _,fun _ _ => rfl,
        fun x hx => (em x hx).elim,fun _ _ hx => (lt_irrefl _ hx).elim,
        fun _ _ _ hx => (lt_irrefl _ hx).elim⟩,fun u => (h u).elim⟩
    obtain ⟨k,⟨bd,out,split,inj,early⟩,pr⟩ := rest
    have lt (x) := lt_of_le_of_lt (bd x) (card_lt_card sub)
    have pos := card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
    have absent : k (m a) = 0 := out _ (fun h => ((part _).mp h).2.2 rfl)
    let w (x : X) := if x = a then s.card else k x
    have wa : w a = s.card := if_pos rfl
    have wx {x} (h : x ≠ a) : w x = k x := if_neg h
    refine ⟨w,⟨?_,?_,?_,?_,?_⟩,wa⟩
    · intro x
      by_cases h : x = a
      · rw [h,wa]
      rw [wx h]
      exact (lt _).le
    · intro x hx
      rw [wx (fun e : x = a => hx (e.symm ▸ ha))]
      exact out _ (fun h => hx (sub.1 h))
    · intro x hx
      by_cases b : x = a
      · subst x
        rw [wa,wx (neq _).symm,absent]
        exact iff_of_true pos rfl
      by_cases c : x = m a
      · subst x
        rw [inv a,wa,wx b,absent]
        simp [pos.ne']
      have ht := (part _).mpr ⟨hx,b,c⟩
      rw [wx b,wx ((part _).mp (ct _ ht)).2.1]
      exact split _ ht
    · intro x y f g e
      by_cases b : x = a
      · by_cases d : y = a
        · exact b.trans d.symm
        rw [b,wa,wx d] at e
        exact ((lt y).ne e.symm).elim
      by_cases c : y = a
      · rw [c,wa,wx b] at e
        exact ((lt x).ne e).elim
      rw [wx b] at f e
      rw [wx c] at g e
      exact inj _ _ f g e
    · intro x y e p l ex ey
      have ny : y ≠ a := by
        rintro rfl
        rw [wa] at l
        by_cases b : x = y
        · rw [b,wa] at l
          exact lt_irrefl _ l
        rw [wx b] at l
        exact (lt _).asymm l
      rw [wx ny] at p l
      by_cases b : x = a
      · subst x
        have ty : y ∈ t := by_contra fun h => p.ne' (out _ h)
        have py : P y := ⟨ty,ny.symm,e,ex,ey⟩
        obtain ⟨z,hz,h0,hf⟩ := pr ⟨y,py⟩
        have zy : z ≠ y := fun h => p.ne' (h ▸ h0)
        refine ⟨?_,z,sub.1 hz.1,hz.2,zy,(wx hz.2.1.symm).trans h0⟩
        apply (cov e a y ny.symm ex ey).resolve_left
        intro oe
        obtain ⟨_,f,fa,fz,of'⟩ := hf ⟨y,py,e,ex,ey,oe⟩
        have eq := uniq _ _ _ of' oe
        subst f
        exact ((thin _ _ _ _ ex ey fz).elim ny.symm
          (fun u => u.elim hz.2.1 zy.symm))
      rw [wx b] at l
      obtain ⟨oy,z,tz,hz,d,h0⟩ := early _ _ _ p l ex ey
      exact ⟨oy,z,sub.1 tz,hz,d,(wx ((part _).mp tz).2.1).trans h0⟩

end Quartic
