import Quartic.Reduction
namespace Quartic
open Finset
variable {V C : Type} {g : V → V → Prop} {c : V → V → C}
  {x y z a b u v : V}

private theorem row3 (h : Simple g) (p : Proper g c) (s : Safe g c)
    (d : x ≠ y) (i : Common g x y a) (j : Common g x y b) (k : Common g x y u)
    (ab : a ≠ b) (au : a ≠ u) (bu : b ≠ u) :
    c y a = c x b ∨ c y a = c x u := by
  have pair {z} (l : Common g x y z) (ne : a ≠ z) :
      c x a = c y z ∨ c y a = c x z := by
    have q := i.square l h d ne
    exact (s q.a q.b q.c q.d q.e q.f).imp_right
      (fun e => (p.sym q.b).symm.trans (e.trans (p.sym q.d)))
  rcases pair j ab with l|l
  · rcases pair k au with m|m
    · exact (bu (p.inj j.2 k.2 (l.symm.trans m))).elim
    exact Or.inr m
  exact Or.inl l

/-- Two triples of common neighbours at the same pole cannot overlap
in exactly two columns. No degree assumption is used. -/
theorem overlap (h : Simple g) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (i : Common g x y a) (j : Common g x y b) (k : Common g x y u)
    (l : Common g x z a) (m : Common g x z b) (n : Common g x z v)
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v) :
    Forces g := by
  intro C c p s
  have ya := row3 h p s xy i j k ab au bu
  have yb := row3 h p s xy j i k ab.symm bu au
  have za := row3 h p s xz l m n ab av bv
  have zb := row3 h p s xz m l n ab.symm bv av
  have no {r t : V} (dx : g x r) (ex : g x t) (rt : r ≠ t) (rv : r ≠ v) (tu : t ≠ u)
      {A B : C} (ha : A = c x r ∨ A = c x u) (hb : B = c x t ∨ B = c x v) : A ≠ B := by
    intro e
    rcases ha with q|q <;> rcases hb with w|w
    · exact rt (p.inj dx ex (q.symm.trans (e.trans w)))
    · exact rv (p.inj dx n.1 (q.symm.trans (e.trans w)))
    · exact tu (p.inj ex k.1 (w.symm.trans (e.symm.trans q)))
    exact uv (p.inj k.1 n.1 (q.symm.trans (e.trans w)))
  have q : Quad g y a z b := ⟨i.2,h.2 _ _ l.2,m.2,h.2 _ _ j.2,yz,ab⟩
  rcases s q.a q.b q.c q.d q.e q.f with e|e
  · exact no j.1 i.1 ab.symm bv au ya zb e
  exact no i.1 j.1 ab av bu yb za ((p.sym q.d).symm.trans (e.symm.trans (p.sym q.b)))

namespace Seven

noncomputable def join (a b : Fin 7) : Prop :=
  (a.val = 0 ∧ b.val ≥ 3) ∨ (a.val = 1 ∧ 3 ≤ b.val ∧ b.val ≤ 5) ∨
    (a.val = 2 ∧ 3 ≤ b.val ∧ b.val ≠ 5)

noncomputable def graph (a b : Fin 7) : Prop := join a b ∨ join b a

noncomputable instance graphDec (a b : Fin 7) : Decidable (graph a b) := by
  unfold graph join
  infer_instance

theorem simple : Simple graph := by constructor <;> decide +kernel

theorem degree : Degree graph 4 := by
  have h : ∀ x, (univ.filter (graph x)).card ≤ 4 := by decide +kernel
  refine ⟨fun x S k => le_trans (card_le_card ?_) (h x),0,{3,4,5,6},?_,?_⟩
  · exact fun z m => mem_filter.mpr ⟨mem_univ z,k z m⟩
  · decide +kernel
  decide +kernel

theorem no_four : NoFour graph := by
  have h : ∀ x y, x ≠ y → (univ.filter (fun z => graph x z ∧ graph y z)).card ≤ 3 := by
    decide +kernel
  intro x y ne S k
  apply le_trans _ (h x y ne)
  exact card_le_card (fun z m => mem_filter.mpr ⟨mem_univ z,k z m⟩)

theorem forces : Forces graph := by
  apply overlap (x := 0) (y := 1) (z := 2) (a := 3) (b := 4) (u := 5) (v := 6) simple <;>
    first | decide | (unfold Common; decide)

theorem boundary : Fintype.card (Fin 7) = 7 ∧ Simple graph ∧ Degree graph 4 ∧
    TriangleFree graph ∧ NoFour graph ∧ Forces graph ∧ ¬Resolved graph ∧ ¬CoreFree graph := by
  have n : ¬ Resolved graph :=
    fun u => (resolved_iff simple degree.1 u).2.2.mp forces no_four
  have tf : ∀ x y z, graph x y → graph y z → ¬graph z x := by decide +kernel
  exact ⟨Fintype.card_fin _,simple,degree,fun {x y z} => tf x y z,no_four,
    forces,n,fun h => n (base_case h)⟩

end Seven
end Quartic
