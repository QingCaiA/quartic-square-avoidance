import Quartic.Switch
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {B : V → V → V} {D : V → V → V → Prop}
  {x y z v w : V}

abbrev Label (V : Type) := Edge V ⊕ Edge V

noncomputable def mainTag (x y : V) : Label V := .inl {x,y}
noncomputable def spare (x y : V) : Label V := .inr {x,y}

theorem tag_swap (x y : V) : mainTag x y = mainTag y x := congrArg Sum.inl (pair_comm _ _)
theorem spare_swap (x y : V) : spare x y = spare y x := congrArg Sum.inr (pair_comm _ _)

theorem pairs {a b c d : V} (h : ({a,b} : Edge V) = {c,d}) (ab : a ≠ b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have u : a ∈ ({c,d} : Edge V) := h ▸ mem_insert_self _ _
  have v : b ∈ ({c,d} : Edge V) := h ▸ (by simp : b ∈ ({a,b} : Edge V))
  rw [mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (ab rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (ab rfl).elim

theorem cancel_pair (h : ({x,y} : Edge V) = {x,z}) : y = z := by
  by_cases e : x = y
  · have m : z ∈ ({x,y} : Edge V) := h.symm ▸ (by simp : z ∈ ({x,z} : Edge V))
    rw [mem_insert,mem_singleton] at m
    exact (m.elim (fun u => u.trans e) id).symm
  exact (pairs h e).elim And.right (fun u => u.2.trans u.1)

def Mark (g : V → V → Prop) (B : V → V → V) (x v : V) := ∃ y, Extra g B x y v

noncomputable def outTag (B : V → V → V) (D : V → V → V → Prop) (x y v : V) : Label V := by
  classical exact if D x y v then mainTag y (B x y) else spare x y

noncomputable def raw (g : V → V → Prop) (B : V → V → V)
    (D : V → V → V → Prop) (x v : V) : Label V := by
  classical
  exact if h : Mark g B x v then outTag B D x h.choose v
    else if k : Mark g B v x then outTag B D v k.choose x
    else mainTag x v

theorem extra_tag (f : Frame g) (s : Anchor g B)
    (u : Extra g B x y v) : raw g B D x v = outTag B D x y v := by
  classical
  have h : Mark g B x v := ⟨y,u⟩
  have eq := u.partner s f.sg h.choose_spec.col.2 h.choose_spec.poles.ne.symm
  simp only [raw,dif_pos h,eq]

theorem raw_sym (_f : Frame g) (s : Anchor g B) (x v : V) :
    raw g B D x v = raw g B D v x := by
  classical
  by_cases h : Mark g B x v
  · have n : ¬Mark g B v x := fun m => m.choose_spec.poles.left (h.choose_spec.low s)
    simp only [raw,dif_pos h,dif_neg n]
  by_cases k : Mark g B v x
  · simp only [raw,dif_pos k,dif_neg h]
  simp only [raw,dif_neg h,dif_neg k]
  exact tag_swap x v

theorem ordinary (n : ¬Mark g B x v) (m : ¬Mark g B v x) :
    raw g B D x v = mainTag x v := by
  classical simp [raw,n,m]

theorem base_tag (f : Frame g) (s : Anchor g B) (p : Poles g x y) (u : Common g x y v) :
    raw g B D x (B x y) = mainTag x (B x y) := by
  apply ordinary
  · rintro ⟨a,k⟩
    have eq := k.partner s f.sg (s.common p u).2 p.ne.symm
    subst a
    exact k.other rfl
  · rintro ⟨a,k⟩
    exact p.left (k.low s)

theorem tag_current (f : Frame g) (s : Anchor g B) (u : Extra g B x y v)
    (h : D x y v) : raw g B D x v = mainTag y (B x y) := by
  classical rw [extra_tag f s u]; simp [outTag,h]

theorem tag_private (f : Frame g) (s : Anchor g B) (u : Extra g B x y v)
    (h : ¬ D x y v) : raw g B D x v = spare x y := by
  classical rw [extra_tag f s u]; simp [outTag,h]

private theorem high_pair (f : Frame g) (s : Anchor g B) (d : Switch g B D)
    (u : Extra g B x y v) (i : Extra g B x z w)
    (eq : raw g B D x v = raw g B D x w) : v = w := by
  have samePole (h : y = z) (k : D x y v ↔ D x z w) : v = w := by
    subst z
    apply Classical.byContradiction
    intro ne
    have := d.columns u i ne
    tauto
  by_cases a : D x y v
  · rw [tag_current f s u a] at eq
    by_cases b : D x z w
    · rw [tag_current f s i b] at eq
      rcases pairs (Sum.inl.inj eq) (sep f.sg (u.hub s).2) with h|h
      · exact samePole h.1 (iff_of_true a b)
      · exact (d.angle u i h.2 h.1.symm a b).elim
    rw [tag_private f s i b] at eq
    contradiction
  rw [tag_private f s u a] at eq
  by_cases b : D x z w
  · rw [tag_current f s i b] at eq
    contradiction
  rw [tag_private f s i b] at eq
  exact samePole (cancel_pair (Sum.inr.inj eq)) (iff_of_false a b)

private theorem unlike (f : Frame g) (s : Anchor g B) (u : Extra g B x y v)
    (a : V) : raw g B D x v ≠ mainTag x a := by
  by_cases z : D x y v
  · rw [tag_current f s u z]
    intro eq
    have m : x ∈ ({y,B x y} : Edge V) := (Sum.inl.inj eq).symm ▸ mem_insert_self _ _
    rw [mem_insert,mem_singleton] at m
    exact m.elim u.poles.ne (sep f.sg (u.hub s).1)
  rw [tag_private f s u z]
  exact fun h => nomatch h

theorem raw_proper (f : Frame g) (s : Anchor g B) (d : Switch g B D) :
    Proper g (raw g B D) := by
  refine ⟨fun {x y} _ => raw_sym f s x y,?_⟩
  intro x v w ev ew eq
  by_cases low : Small g x
  · rw [raw_sym f s x v,raw_sym f s x w] at eq
    have free {a} : ¬Mark g B x a := fun k => k.choose_spec.poles.left low
    have test {a b} (k : Mark g B a x) (i : g x b)
        (co : raw g B D a x = raw g B D b x) : a = b := by
      by_cases e : a = b
      · exact e
      obtain ⟨y,u⟩ := k
      have z := u.partner s f.sg (f.sg.2 _ _ i) (Ne.symm e)
      subst y
      by_cases dir : D a b x
      · rw [tag_current f s u dir,tag_private f s (u.rev s) ((d.poles u).mp dir)] at co
        contradiction
      have db := (d.poles (u.rev s)).mpr dir
      rw [tag_private f s u dir,tag_current f s (u.rev s) db] at co
      contradiction
    by_cases a : Mark g B v x
    · exact test a ew eq
    by_cases b : Mark g B w x
    · exact (test b ev eq.symm).symm
    rw [ordinary a free,ordinary b free,tag_swap v x,tag_swap w x] at eq
    exact cancel_pair (Sum.inl.inj eq)
  have free {a} : ¬Mark g B a x := fun k => low (k.choose_spec.low s)
  by_cases a : Mark g B x v
  · by_cases b : Mark g B x w
    · exact high_pair f s d a.choose_spec b.choose_spec eq
    rw [ordinary b free] at eq
    exact (unlike f s a.choose_spec _ eq).elim
  rw [ordinary a free] at eq
  by_cases b : Mark g B x w
  · exact (unlike f s b.choose_spec _ eq.symm).elim
  rw [ordinary b free] at eq
  exact cancel_pair (Sum.inl.inj eq)

end Quartic
