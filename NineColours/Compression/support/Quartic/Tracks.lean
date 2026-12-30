import Quartic.AuditFan

namespace Quartic.Patch
open Finset
variable {V T : Type} {g : V → V → Prop} {t : V → V → T} {a : T}

/-- A matching can be listed from one edge, attaching each further
edge by two side edges of a square. We only need the two contacts. -/
inductive Track (g : V → V → Prop) (t : V → V → T) (a : T) :
    ℕ → Finset V → Prop where
  | start (u v : V) (e : g u v) (col : t u v = a)
      (S : Finset V) (m : ∀ z, z ∈ S ↔ z = u ∨ z = v) : Track g t a 1 S
  | step {n : ℕ} {S : Finset V} (h : Track g t a n S)
      (u v p r : V) (e : g u v) (col : t u v = a)
      (up : g u p) (vr : g v r) (hp : p ∈ S) (hr : r ∈ S)
      (hu : u ∉ S) (hv : v ∉ S)
      (S' : Finset V) (m : ∀ z, z ∈ S' ↔ z ∈ S ∨ z = u ∨ z = v) :
      Track g t a (n+1) S'

def Short (g : V → V → Prop) (t : V → V → T) (a : T) (b : ℕ) :=
  ∀ ⦃u v⦄, g u v → t u v = a →
    ∃ n S, Track g t a n S ∧ n ≤ b ∧ ∀ ⦃x y⦄, g x y → t x y = a → x ∈ S

variable [Fintype V]

noncomputable def localTags (g : V → V → Prop) (t : V → V → T) (S : Finset V) (a : T) :
    Finset T := by
  classical
  exact (S.biUnion fun v => ((univ.filter (g v)).image (t v))).erase a

theorem local_mem {S : Finset V} {b : T} :
    b ∈ localTags g t S a ↔ b ≠ a ∧ ∃ u ∈ S, ∃ v, g u v ∧ t u v = b := by
  classical
  simp [localTags]

theorem track_bound (s : Simple g) (d : AtMost g 4)
    (sym : ∀ ⦃u v⦄, g u v → t u v = t v u)
    {n : ℕ} {S : Finset V} (h : Track g t a n S) :
    (localTags g t S a).card ≤ 4*n+2 := by
  classical
  let adj (u : V) := univ.filter (g u)
  have mem {u v} : v ∈ adj u ↔ g u v := by simp [adj]
  have bound {u v} (uv : g u v) : ((adj u).erase v).card ≤ 3 := by
    rw [card_erase_of_mem (mem.mpr uv)]
    have := d u (adj u) fun _ m => mem.mp m
    omega
  have two {u v p} (uv : g u v) (up : g u p) (neq : p ≠ v) :
      (((adj u).erase v).erase p).card ≤ 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨neq,mem.mpr up⟩)]
    have := bound uv
    omega
  induction h with
  | start u v e col S m =>
    let X := ((adj u).erase v).image (t u)
    let Y := ((adj v).erase u).image (t v)
    have sub : localTags g t S a ⊆ X ∪ Y := by
      intro b k
      obtain ⟨ne,x,w,y,xy,rfl⟩ := local_mem.mp k
      rcases (m _).mp w with rfl|rfl
      · exact mem_union_left _ (mem_image.mpr ⟨y,mem_erase.mpr
          ⟨fun eq => ne (eq ▸ col),mem.mpr xy⟩,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr
        ⟨fun eq => ne (eq ▸ (sym e).symm.trans col),mem.mpr xy⟩,rfl⟩)
    change (localTags g t S a).card ≤ 3+3
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (bound e))
        (card_image_le.trans (bound (s.2 _ _ e)))))
  | @step n S _ u v p r e col up vr hp hr hu hv S' m ih =>
    let X := (((adj u).erase v).erase p).image (t u)
    let Y := (((adj v).erase u).erase r).image (t v)
    have sub : localTags g t S' a ⊆ localTags g t S a ∪ (X ∪ Y) := by
      intro b k
      obtain ⟨ne,x,w,y,xy,rfl⟩ := local_mem.mp k
      rcases (m _).mp w with wx|rfl|rfl
      · exact mem_union_left _ (local_mem.mpr ⟨ne,x,wx,y,xy,rfl⟩)
      · by_cases eq : y = p
        · subst y
          exact mem_union_left _ (local_mem.mpr ⟨ne,p,hp,x,s.2 _ _ xy,(sym xy).symm⟩)
        exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨y,mem_erase.mpr
          ⟨eq,mem_erase.mpr ⟨fun f => ne (f ▸ col),mem.mpr xy⟩⟩,rfl⟩))
      by_cases eq : y = r
      · subst y
        exact mem_union_left _ (local_mem.mpr ⟨ne,r,hr,x,s.2 _ _ xy,(sym xy).symm⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr
        ⟨eq,mem_erase.mpr ⟨fun f => ne (f ▸ (sym e).symm.trans col),mem.mpr xy⟩⟩,rfl⟩))
    have bx : X.card ≤ 2 := card_image_le.trans (two e up (fun eq => hv (eq ▸ hp)))
    have by' : Y.card ≤ 2 := card_image_le.trans (two (s.2 _ _ e) vr (fun eq => hu (eq ▸ hr)))
    have b := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ih ((card_union_le _ _).trans (Nat.add_le_add bx by'))))
    omega

end Quartic.Patch
