import Quartic.Poles

namespace Quartic
open Finset
variable {V : Type} {g : V → V → Prop} {B : V → V → V} {x y z v w : V}

structure Switch (g : V → V → Prop) (B : V → V → V) (D : V → V → V → Prop) : Prop where
  poles : ∀ ⦃x y v⦄, Extra g B x y v → (D x y v ↔ ¬D y x v)
  columns : ∀ ⦃x y v w⦄, Extra g B x y v → Extra g B x y w → v ≠ w → (D x y v ↔ ¬D x y w)
  angle : ∀ ⦃x y z v w⦄, Extra g B x y v → Extra g B x z w → B x y = z →
    B x z = y → D x y v → ¬ D x z w

private theorem solo [Fintype V] (f : Frame g) (s : Anchor g B)
    (u : Extra g B x y v) (i : Extra g B x z w) (ez : B x y = z) (ey : B x z = y) :
    ¬ ∃ a, Extra g B x y a ∧ v ≠ a := by
  classical
  have xy : g x y := ey ▸ (i.hub s).1
  have xz : g x z := ez ▸ (u.hub s).1
  have yz : y ≠ z := sep f.sg (show g y z from ez ▸ (u.hub s).2)
  have ny {a b} (r : Extra g B x b a) : a ≠ y := fun h =>
    u.poles.right (h ▸ r.low s)
  have nz {a b} (r : Extra g B x b a) : a ≠ z := fun h =>
    i.poles.right (h ▸ r.low s)
  have cap (T : Finset V) (ht : ∀ b ∈ T, g x b ∧ b ≠ z) : T.card ≤ 3 := by
    have out : z ∉ T := fun h => (ht z h).2 rfl
    have le := f.deg x (insert z T) (by
      intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact xz
      · exact (ht b h).1)
    rw [card_insert_of_not_mem out] at le
    omega
  have diff {a} (r : Extra g B x y a) : a ≠ w := by
    intro h
    subst w
    exact yz.symm (r.partner s f.sg i.col.2 i.poles.ne.symm)
  rintro ⟨a,r,d⟩
  have he := fourth (P := fun b => g x b ∧ b ≠ z) cap
    ⟨xy,yz⟩ ⟨u.col.1,nz u⟩ ⟨i.col.1,nz i⟩ ⟨r.col.1,nz r⟩
    (ny u).symm (ny i).symm (diff u)
  exact diff r ((he.resolve_left (ny r)).resolve_left d.symm)

private def around (i j k : ℕ) :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

/-- One extra column uses cyclic order. Two extra columns use opposite
orientations, compared in the same order on both sides. -/
theorem switches [Fintype V] (f : Frame g) (s : Anchor g B) : ∃ D, Switch g B D := by
  classical
  let n := fun x : V => (Fintype.equivFin V x).val
  have ne {a b} (h : a ≠ b) : n a ≠ n b :=
    fun e => h ((Fintype.equivFin V).injective (Fin.ext e))
  let has x y v := ∃ w, Extra g B x y w ∧ v ≠ w
  let D x y v := if h : has x y v then (n x < n y ↔ n v < n h.choose)
    else around (n x) (n y) (n (B x y))
  have two {a b c d} (u : Extra g B a b c) (i : Extra g B a b d) (k : c ≠ d) :
      D a b c ↔ (n a < n b ↔ n c < n d) := by
    have h : has a b c := ⟨d,i,k⟩
    have eq := u.unique s f h.choose_spec.1 i h.choose_spec.2 k
    simp only [D,dif_pos h,eq]
  have lone {a b c} (h : ¬has a b c) :
      D a b c ↔ around (n a) (n b) (n (B a b)) := by simp only [D,dif_neg h]
  refine ⟨D,?_,?_,?_⟩
  · intro a b c u
    have ab := ne u.poles.ne
    by_cases h : has a b c
    · obtain ⟨d,i,k⟩ := h
      rw [two u i k,two (u.rev s) (i.rev s) k]
      omega
    have h' : ¬has b a c := by
      rintro ⟨d,i,k⟩
      exact h ⟨d,i.rev s,k⟩
    rw [lone h,lone h',← s.swap u.poles.ne]
    have l := ne (sep f.sg (u.hub s).1)
    have r := ne (sep f.sg (u.hub s).2)
    unfold around
    omega
  · intro a b c d u i k
    rw [two u i k,two i u k.symm]
    have := ne k
    omega
  · intro a b d c e u i bd db
    rw [lone (solo f s u i bd db),lone (solo f s i u db bd),bd,db]
    unfold around
    omega

end Quartic
