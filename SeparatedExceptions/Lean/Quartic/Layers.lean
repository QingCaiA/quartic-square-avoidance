import Quartic.Extension
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g r t : V → V → Prop}
  {q d : ℕ} {p : Link t → Prop}

structure Layer (g r t : V → V → Prop) : Prop where
  old : Simple r
  new : Simple t
  split : ∀ x y, g x y ↔ r x y ∨ t x y
  dis : ∀ ⦃x y⦄, t x y → ¬r x y
  closed : ∀ ⦃x y z w⦄, Quad g x y z w → Quad r x y z w ∨ Quad t x y z w

omit [Fintype V] in
theorem Layer.live (l : Layer g r t) {a : Edge V} (h : Live t a) : Live g a ∧ ¬Live r a := by
  obtain ⟨x,y,k,rfl⟩ := h
  exact ⟨⟨x,y,(l.split _ _).mpr (Or.inr k),rfl⟩,
    fun u => l.dis k ((live_pair l.old).mp u)⟩

omit [Fintype V] in
theorem Layer.fresh (l : Layer g r t) {a : Edge V} (h : Live g a) (n : ¬Live r a) :
    Live t a := by
  obtain ⟨x,y,k,rfl⟩ := h
  exact ⟨x,y,((l.split _ _).mp k).resolve_left (fun u => n ⟨_,_,u,rfl⟩),rfl⟩

omit [Fintype V] in
theorem Layer.step (l : Layer g r t) {a b} (s : Step side p a b) (ne : b ≠ a) :
    Step side (fun _ : Link g => True) a b := by
  obtain ⟨x,y,_,rfl⟩ := live_side s.choose_spec.2.1
  obtain ⟨z,w,k,_,rfl⟩ := from_edge l.new s ne
  have u : Below t g := fun {_ _} e => (l.split _ _).mpr (Or.inr e)
  let m : Quad g x y z w := ⟨u k.a,u k.b,u k.c,u k.d,k.e,k.f⟩
  exact ⟨link m,trivial,first m,last m⟩

theorem layer_cost (h : Simple g) (deg : AtMost g d) (l : Layer g r t)
    (c : Choice t p) {e} (le : Live t e) :
    ((cell (Together side p) e).biUnion (rim g)).card < limit d := by
  let B := bag side p e
  obtain ⟨a,ha,sz,prop⟩ := centre c.2 (width l.new) e
  have la : Live t a := by
    rcases inside.mp ha with eq|⟨_,_,_,_,_,f,_⟩
    · exact eq ▸ le
    · exact live_side f
  let D := fun b => rim g b \ rim g a
  have ex : ((B.erase a).biUnion D).card ≤ (B.erase a).card * (2*(d-2)) := by
    apply card_biUnion_le_card_mul
    intro b hb
    obtain ⟨ne,m⟩ := mem_erase.mp hb
    exact extra_size h deg (l.step (prop b m ne) ne) ne
  have small : (B.erase a).card ≤ 2 := by
    change B.card ≤ 3 at sz
    rw [card_erase_of_mem ha]
    exact Nat.sub_le_sub_right sz 1
  have sub : B.biUnion (rim g) ⊆ rim g a ∪ (B.erase a).biUnion D := by
    intro f hf
    obtain ⟨b,hb,k⟩ := mem_biUnion.mp hf
    by_cases m : f ∈ rim g a
    · exact mem_union_left _ m
    have ne : b ≠ a := fun e => m (e ▸ k)
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne,hb⟩,mem_sdiff.mpr ⟨k,m⟩⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  have j := ex.trans (Nat.mul_le_mul_right _ small)
  have k := rim_size h deg (l.live la).1
  change (B.biUnion (rim g)).card < _
  unfold limit
  omega

theorem thin_layer (h : Simple g) (deg : AtMost g d) (l : Layer g r t)
    (nf : NoFan t) (ld : Load t 2) (enough : limit d ≤ q) :
    ∃ T, Peel g r T q := by
  obtain ⟨p,c⟩ := select l.new ld
  refine ⟨Together side p,l.old,fun {_ _} e => (l.split _ _).mpr (Or.inl e),
    ⟨fun _ => Or.inl rfl,fun h => Together.sym h,fun h k => Together.trans c.2 h k⟩,?_,?_,?_⟩
  · intro a b z ne
    obtain ⟨_,_,_,_,ea,_⟩ := z.resolve_left ne
    have m := l.live (live_side ea)
    exact ⟨m.1,m.2,match_class l.new nf c z ne⟩
  · intro a la n
    exact lt_of_lt_of_le (layer_cost h deg l c (l.fresh la n)) enough
  · intro x y z w s
    rcases l.closed s with a|a
    · exact Or.inl a
    right
    exact (one c a).imp (fun u => Step.join ⟨_,u,first a,last a⟩)
      (fun u => Step.join ⟨_,u,first a.rot,last a.rot⟩)

theorem layer_extension (h : Simple g) (deg : AtMost g 4) (l : Layer g r t)
    (nf : NoFan t) (ld : Load t 2) (enough : 15 ≤ q)
    {c : V → V → Fin q} (pc : Proper r c) (sc : Safe r c) :
    ∃ f : V → V → Fin q, Proper g f ∧ Safe g f ∧ ∀ x y, r x y → f x y = c x y := by
  obtain ⟨_,u⟩ := thin_layer h deg l nf ld enough
  exact extend h u (by omega) pc sc

end Quartic
