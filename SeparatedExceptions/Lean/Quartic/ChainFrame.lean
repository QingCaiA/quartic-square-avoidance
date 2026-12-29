import Quartic.Chain
namespace Quartic
open Finset Triple
namespace Chain
variable {n : ℕ} {x y z w : V n}

noncomputable abbrev A (i : Fin (n+1)) : V n := (i,0)
noncomputable abbrev B (i : Fin (n+1)) : V n := (i,1)
noncomputable abbrev C (i : Fin (n+1)) : V n := (i,2)

theorem data_of (h : diagonal x y) :
    x = A x.1 ∧ y = B y.1 ∧ x.1.val+1 = y.1.val := by
  unfold diagonal at h
  exact ⟨Prod.ext rfl (Fin.ext h.1),Prod.ext rfl (Fin.ext h.2.1),h.2.2⟩

theorem columns3 (h : diagonal x y) :
    Common graph x y (B x.1) ∧ Common graph x y (A y.1) ∧ Common graph x y (C x.1) := by
  unfold diagonal at h
  unfold Common graph core leaf A B C
  have u : x.2 = 0 := Fin.ext h.1
  have v : y.2 = 1 := Fin.ext h.2.1
  rw [u,v]
  simp [show (2 : Fin 3).val = 2 by rfl]
  omega

theorem is_rich (h : diagonal x y) : Rich graph x y := by
  obtain ⟨a,b,c⟩ := columns3 h
  unfold diagonal at h
  exact ⟨fun e => by subst y; omega,_,_,_,a,b,c,
    fun e => (by decide : (1 : Fin 3) ≠ 0) (Prod.mk.inj e).2,
    fun e => (by decide : (1 : Fin 3) ≠ 2) (Prod.mk.inj e).2,
    fun e => (by decide : (0 : Fin 3) ≠ 2) (Prod.mk.inj e).2⟩

theorem three_only (h : diagonal x y) (t : Common graph x y z) :
    z = B x.1 ∨ z = A y.1 ∨ z = C x.1 := by
  have f : z.1 = x.1 ∧ z.2.val = 1 ∨ z.1 = y.1 ∧ z.2.val = 0 ∨
      z.1 = x.1 ∧ z.2.val = 2 := by
    unfold diagonal at h
    unfold Common graph core leaf at t
    omega
  rcases f with k|k|k
  · exact .inl (Prod.ext k.1 (Fin.ext k.2))
  · exact .inr (.inl (Prod.ext k.1 (Fin.ext k.2)))
  exact .inr (.inr (Prod.ext k.1 (Fin.ext k.2)))

theorem one (p : Quad graph x z y w) (h : diagonal x y) :
    ¬diagonal z w := by
  have i := p.a
  have j := p.b
  have k := p.c
  have l := p.d
  unfold diagonal at *
  unfold graph core leaf at i j k l
  intro m
  omega

theorem unique_side : UniqueSide (graph (n := n)) := by
  intro x a y b p l t
  rcases rich_diag l with h|h <;> rcases rich_diag t with k|k
  · exact one p h k
  · exact one (p.rev simple).rot h k
  · exact one ((p.rev simple).rot.rot.rot) h k
  exact one p.rot.rot h k

theorem cover : Covered (graph (n := n)) := by
  intro x a y b p
  have i : Common graph x y a := ⟨p.a,simple.2 _ _ p.b⟩
  have j : Common graph x y b := ⟨simple.2 _ _ p.d,p.c⟩
  have u : Common graph a b x := ⟨simple.2 _ _ p.a,p.d⟩
  have v : Common graph a b y := ⟨p.b,simple.2 _ _ p.c⟩
  have r {x y : V n} (h : diagonal x y ∨ diagonal y x) : Rich graph x y :=
    h.elim is_rich (fun a => (is_rich a).flip)
  by_cases ex : x.2.val = 2
  · exact .inr (r (leaf_diag u ex p.f))
  by_cases ey : y.2.val = 2
  · exact .inr (r (leaf_diag v ey p.f))
  by_cases ea : a.2.val = 2
  · exact .inl (r (leaf_diag i ea p.e))
  by_cases eb : b.2.val = 2
  · exact .inl (r (leaf_diag j eb p.e))
  rcases (common_core i j p.e p.f (by omega) (by omega) (by omega) (by omega)).2.2 with
      h|h|h|h
  · exact .inl (is_rich h)
  · exact .inl (is_rich h).flip
  · exact .inr (is_rich h)
  exact .inr (is_rich h).flip

theorem fifteen_chain : Free (graph (n := n)) 15 := by
  have nf : NoFour (graph (n := n)) := by
    intro x y ne S m
    by_cases w : S.card ≤ 2
    · omega
    have tall : Rich graph x y := by
      obtain ⟨a,i,b,j,c,k,u,v,w⟩ := two_lt_card.mp (show 2 < S.card by omega)
      exact ⟨ne,_,_,_,m a i,m b j,m c k,u,v,w⟩
    have bound {x y : V n} (h : diagonal x y) (r : ∀ z ∈ S, Common graph x y z) :
        S.card ≤ 3 := by
      have sub : S ⊆ {B x.1,A y.1,C x.1} := by
        intro z i
        simpa only [mem_insert,mem_singleton] using three_only h (r z i)
      have l := card_insert_le (B x.1) {A y.1,C x.1}
      have t : ({A y.1,C x.1} : Finset (V n)).card ≤ 2 := card_le_two
      exact (card_le_card sub).trans (by omega)
    rcases rich_diag tall with t|t
    · exact bound t m
    exact bound t (fun z i => (m z i).rev)
  exact (classification15 simple degree unique_side cover (no_fan tri)).2.1.mpr nf

end Chain
end Quartic

