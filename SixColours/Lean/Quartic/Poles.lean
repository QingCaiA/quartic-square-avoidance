import Quartic.Layers

namespace Quartic
open Finset

variable {V : Type} {g : V → V → Prop}

def Small (g : V → V → Prop) (v : V) :=
  ∀ ⦃a b z⦄, g v a → g v b → g v z → a ≠ b → z = a ∨ z = b

def CoreFree (g : V → V → Prop) :=
  ∀ ⦃x y z w⦄, Quad g x y z w → Small g x ∨ Small g y ∨ Small g z ∨ Small g w

def Common (g : V → V → Prop) (a b z : V) := g a z ∧ g b z

def NoFour (g : V → V → Prop) :=
  ∀ ⦃a b⦄, a ≠ b → ∀ S : Finset V, (∀ z ∈ S, Common g a b z) → S.card ≤ 3

structure Frame (g : V → V → Prop) : Prop where
  sg : Simple g
  deg : AtMost g 4
  cf : CoreFree g
  nf : NoFour g

def Separated (g : V → V → Prop) :=
  ∀ ⦃x y⦄, g x y → Small g x → ¬Small g y

structure Poles (g : V → V → Prop) (x y : V) : Prop where
  ne : x ≠ y
  left : ¬ Small g x
  right : ¬ Small g y

variable {a b c x y z v w : V}
theorem Poles.rev (p : Poles g x y) : Poles g y x := ⟨p.ne.symm,p.right,p.left⟩

theorem Common.rev (u : Common g x y z) : Common g y x z := ⟨u.2,u.1⟩

theorem Common.square (u : Common g x y z) (i : Common g x y w)
    (h : Simple g) (k : x ≠ y) (j : z ≠ w) : Quad g x z y w :=
  ⟨u.1,h.2 _ _ u.2,i.2,h.2 _ _ i.1,k,j⟩

theorem fourth {a b c d : V} {P : V → Prop} (cap : ∀ S : Finset V, (∀ z ∈ S, P z) → S.card ≤ 3)
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  classical
  apply Classical.byContradiction
  intro hn
  have no : d ∉ ({a,b,c} : Finset V) := by simpa only [mem_insert,mem_singleton] using hn
  have h := cap (insert d {a,b,c}) (by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> assumption)
  rw [card_insert_of_not_mem no,card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩] at h
  omega

structure Anchor (g : V → V → Prop) (b : V → V → V) : Prop where
  common : ∀ ⦃x y z⦄, Poles g x y → Common g x y z → Common g x y (b x y)
  first : ∀ ⦃x y z⦄, Poles g x y → Common g x y z → ¬Small g z → z = b x y
  swap : ∀ ⦃x y⦄, x ≠ y → b x y = b y x

theorem anchors [Fintype V] (f : Frame g) : ∃ b, Anchor g b := by
  classical
  have ex (x y : V) : ∃ t,
      (∀ z, Poles g x y → Common g x y z → Common g x y t) ∧
      (∀ z, Poles g x y → Common g x y z → ¬Small g z → z = t) := by
    by_cases k : ∃ z, Common g x y z ∧ ¬Small g z
    · obtain ⟨t,u,v⟩ := k
      refine ⟨t,fun _ _ _ => u,?_⟩
      intro z p a n
      by_cases e : z = t
      · exact e
      rcases f.cf (a.square u f.sg p.ne e) with h|h|h|h
      · exact (p.left h).elim
      · exact (n h).elim
      · exact (p.right h).elim
      · exact (v h).elim
    by_cases l : ∃ z, Common g x y z
    · obtain ⟨t,u⟩ := l
      exact ⟨t,fun _ _ _ => u,fun z _ e h => (k ⟨z,e,h⟩).elim⟩
    exact ⟨x,fun z _ e => (l ⟨z,e⟩).elim,fun z _ e => (l ⟨z,e⟩).elim⟩
  choose t ht using ex
  let n := Fintype.equivFin V
  let b (x y : V) := if (n x).val < (n y).val then t x y else t y x
  refine ⟨b,?_,?_,?_⟩
  · intro x y z p u
    unfold b
    split
    · exact (ht _ _).1 _ p u
    · exact ((show Common g y x _ from (ht _ _).1 _ p.rev u.rev)).rev
  · intro x y z p u v
    unfold b
    split
    · exact (ht _ _).2 _ p u v
    · exact (ht _ _).2 _ p.rev u.rev v
  · intro x y d
    have ne : (n x).val ≠ (n y).val := fun h => d (n.injective (Fin.ext h))
    unfold b
    split <;> split <;> first | rfl | omega

structure Extra (g : V → V → Prop) (b : V → V → V) (x y v : V) : Prop where
  poles : Poles g x y
  col : Common g x y v
  other : v ≠ b x y

variable {B : V → V → V}

theorem Extra.low (u : Extra g B x y v) (s : Anchor g B) : Small g v :=
  Classical.byContradiction fun n => u.other (s.first u.poles u.col n)

theorem Extra.rev (u : Extra g B x y v) (s : Anchor g B) : Extra g B y x v :=
  ⟨u.poles.rev,u.col.rev,fun h => u.other (h.trans (s.swap u.poles.ne).symm)⟩

theorem Extra.hub (u : Extra g B x y v) (s : Anchor g B) : Common g x y (B x y) :=
  s.common u.poles u.col

theorem Extra.partner (u : Extra g B x y v) (s : Anchor g B) (h : Simple g)
    (k : g z v) (d : z ≠ x) : z = y :=
  ((u.low s) (h.2 _ _ u.col.1) (h.2 _ _ u.col.2) (h.2 _ _ k) u.poles.ne).resolve_left d

theorem Extra.unique (u : Extra g B x y v) (s : Anchor g B) (f : Frame g)
    (m : Extra g B x y w) (k : Extra g B x y z) (vw : v ≠ w) (vz : v ≠ z) : w = z := by
  have d := fourth (P := Common g x y) (f.nf u.poles.ne)
    (u.hub s) u.col m.col k.col u.other.symm m.other.symm vw
  exact (((d.resolve_left k.other).resolve_left vz.symm)).symm

end Quartic
