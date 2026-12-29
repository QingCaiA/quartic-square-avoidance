import Quartic.Growth
namespace Quartic
open Finset Growth

variable {V C : Type} [DecidableEq V] {g : V → V → Prop}
  {F : Edge V → C} {x y z t : V} {e f : Edge V}

def DistinctAt (g : V → V → Prop) (F : Edge V → C) :=
  ∀ e f, Live g e → Live g f → e ≠ f → ¬ Disjoint e f → F e ≠ F f

def Hop (g : V → V → Prop) (F : Edge V → C) (e f : Edge V) :=
  F e = F f ∧ ∃ x y z t, Quad g x y z t ∧ e = {x,y} ∧ f = {z,t}

theorem Hop.flip (h : Hop g F e f) : Hop g F f e := by
  obtain ⟨c,x,y,z,t,p,rfl,rfl⟩ := h
  exact ⟨c.symm,_,_,_,_,p.rot.rot,rfl,rfl⟩

theorem Hop.live (h : Hop g F e f) : Live g e := by
  obtain ⟨_,x,y,z,t,p,rfl,rfl⟩ := h
  exact ⟨_,_,p.a,rfl⟩

theorem Hop.orient (s : Simple g) (h : Hop g F {x,y} f) :
    ∃ z t, Quad g x y z t ∧ f = {z,t} := by
  obtain ⟨_,a,b,z,t,p,eq,rfl⟩ := h
  have hx : x ∈ ({a,b} : Edge V) := eq ▸ mem_insert_self _ _
  have hy : y ∈ ({a,b} : Edge V) := eq ▸ (by simp : y ∈ ({x,y} : Edge V))
  have ne := sep s ((live_pair s).mp (show Live g {x,y} from ⟨a,b,p.a,eq⟩))
  rw [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · contradiction
  · exact ⟨_,_,p,rfl⟩
  · exact ⟨_,_,p.rev s,pair_comm _ _⟩
  contradiction

theorem same_ink (p : Reach (Hop g F) e f) : F e = F f :=
  p (fun a => F e = F a) rfl (fun {_ _} a b => b.trans a.1)

theorem live_end (u : Live g e) (p : Reach (Hop g F) e f) : Live g f :=
  p (Live g) u (fun {_ _} h _ => h.flip.live)

theorem other_live (p : Reach (Hop g F) e f) (d : e ≠ f) : Live g e := by
  have h := p (fun b => b = e ∨ Live g b) (.inl rfl) (fun {_ _} t _ => .inr t.flip.live)
  exact live_end (h.resolve_left d.symm) ((equiv (R := Hop g F) (fun {_ _} t => t.flip)).symm p)

/-- Every edge has an endpoint of degree at most D+1. -/
def Narrow (g : V → V → Prop) (D : ℕ) :=
  ∀ ⦃x y⦄, g x y → (∀ S : Finset V, (∀ z ∈ S, g x z) → S.card ≤ D+1) ∨
    (∀ S : Finset V, (∀ z ∈ S, g y z) → S.card ≤ D+1)

variable [Fintype V]

theorem track_degree {D : ℕ} (s : Simple g) (k : DistinctAt g F) (d : Narrow g D)
    (e : Edge V) : (allTo (Hop g F) e).card ≤ D := by
  classical
  have aux (x y : V) (p : g x y)
      (l : ∀ S : Finset V, (∀ z ∈ S, g x z) → S.card ≤ D+1) :
      (allTo (Hop g F) {x,y}).card ≤ D := by
    let A := allTo (Hop g F) {x,y}
    let S := (nbr g x).erase y
    have bound : S.card ≤ D := by
      have u := l (nbr g x) (fun _ h => adj.mp h)
      unfold S
      rw [card_erase_of_mem (adj.mpr p)]
      omega
    have witness (b : Edge V) (u : b ∈ A) : ∃ z, z ∈ S ∧ z ∈ b := by
      obtain ⟨z,t,r,rfl⟩ := (to_mem.mp u).orient s
      exact ⟨t,mem_erase.mpr ⟨r.f.symm,adj.mpr (s.2 _ _ r.d)⟩,by simp⟩
    letI : Nonempty V := ⟨x⟩
    choose! j hj using witness
    apply le_trans _ bound
    apply card_le_card_of_injOn j (fun b u => (hj b u).1)
    intro b u c v eq
    have a := to_mem.mp u
    have m := to_mem.mp v
    by_contra ne
    exact k b c a.flip.live m.flip.live ne
      (not_disjoint_iff.mpr ⟨j b,(hj b u).2,eq.symm ▸ (hj c v).2⟩) (a.1.symm.trans m.1)
  by_cases h : Live g e
  · obtain ⟨x,y,p,rfl⟩ := h
    rcases d p with l|l
    · exact aux x y p l
    rw [pair_comm]
    exact aux y x (s.2 _ _ p) l
  have m : allTo (Hop g F) e = ∅ :=
    by ext z; exact iff_of_false (fun a => h (to_mem.mp a).live) (by simp)
  simp [m]

theorem ball_live {n : ℕ} (u : Live g e) (h : f ∈ ball (Hop g F) e n) :
    Live g f ∧ F e = F f := by
  induction n generalizing f with
  | zero =>
    rw [ball_zero,mem_singleton] at h
    exact h.symm ▸ (show Live g e ∧ F e = F e from ⟨u,rfl⟩)
  | succ n ih =>
    rw [ball_step] at h
    rcases mem_union.mp h with p|p
    · exact ih p
    obtain ⟨b,q,r⟩ := mem_biUnion.mp p
    have l := to_mem.mp r
    exact ⟨l.flip.live,(ih q).2.trans l.1⟩

end Quartic
