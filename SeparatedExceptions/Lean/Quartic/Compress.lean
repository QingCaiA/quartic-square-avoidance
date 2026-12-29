import Quartic.Count
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {B : V → V → V} {D : V → V → V → Prop}

noncomputable def emptyG (V : Type) := fun (_ _ : V) => False

private theorem local_cost (f : Frame g) (s : Anchor g B) {F : Finset (Edge V)}
    (m : Matching F) (live : ∀ e ∈ F, Live g e)
    {x y : V} (a : g x y)
    (co : ∀ u v, g u v → ({u,v} : Edge V) ∈ F → raw g B D u v = raw g B D x y) :
    (F.biUnion (rim g)).card ≤ 12 := by
  have kind : (∃ i j, raw g B D x y = mainTag i j) ∨ ∃ i j, raw g B D x y = spare i j := by
    by_cases h : Mark g B x y
    · obtain ⟨z,r⟩ := h
      by_cases k : D x z y
      · exact Or.inl ⟨_,_,tag_current f s r k⟩
      exact Or.inr ⟨_,_,tag_private f s r k⟩
    by_cases t : Mark g B y x
    · obtain ⟨z,r⟩ := t
      rw [raw_sym f s x y]
      by_cases k : D y z x
      · exact Or.inl ⟨_,_,tag_current f s r k⟩
      exact Or.inr ⟨_,_,tag_private f s r k⟩
    exact Or.inl ⟨x,y,ordinary h t⟩
  rcases kind with ⟨i,j,k⟩|⟨i,j,k⟩
  · apply petals f m (origin f s a k).1
    intro e he
    obtain ⟨u,v,l,rfl⟩ := live e he
    exact (origin f s l ((co u v l he).trans k)).2
  have sz : F.card ≤ 2 := by
    apply le_trans _ (card_le_two (a := i) (b := j))
    apply hit_bound m
    intro e he
    obtain ⟨u,v,l,rfl⟩ := live e he
    rcases spare_support f s ((co u v l he).trans k) with r|r
    · exact ⟨i,by simp,r⟩
    exact ⟨j,by simp,r⟩
  have b := card_biUnion_le_card_mul F (rim g) 6 (fun e he => rim_size f.sg f.deg (live e he))
  omega

theorem separated_palette (f : Frame g) (ind : Separated g) : Free g 13 := by
  classical
  obtain ⟨B,s⟩ := anchors f
  obtain ⟨D,d⟩ := switches f s
  have proper := raw_proper f s d
  have safe := raw_safe f s d ind
  obtain ⟨u,tag,apart⟩ := encode f.sg proper
  let T (a b : Edge V) := a = b ∨ (Live g a ∧ Live g b ∧ u a = u b)
  have eq : Equivalence T := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro a b (e|⟨i,j,e⟩)
      · exact Or.inl e.symm
      exact Or.inr ⟨j,i,e.symm⟩
    rintro a b c h k
    rcases h with rfl|⟨i,_,h⟩
    · exact k
    rcases k with rfl|⟨_,j,k⟩
    · exact Or.inr ⟨i,by assumption,h⟩
    exact Or.inr ⟨i,j,h.trans k⟩
  have sep' {a b} (h : T a b) (n : a ≠ b) : Disjoint a b := by
    obtain ⟨i,j,e⟩ := h.resolve_left n
    exact Classical.byContradiction fun k => apart _ _ i j n k e
  have pe : Peel g (emptyG V) T 13 := by
    refine ⟨⟨fun _ => id,fun _ _ => id⟩,fun {_ _} e => False.elim e,eq,?_,?_,?_⟩
    · intro a b h n
      exact ⟨(h.resolve_left n).1,fun ⟨_,_,e,_⟩ => e,sep' h n⟩
    · intro a l _
      obtain ⟨x,y,xy,rfl⟩ := l
      have mat : Matching (cell T {x,y}) := fun _ i _ j =>
        sep' (eq.trans (eq.symm (cell_mem.mp i)) (cell_mem.mp j))
      have live : ∀ a ∈ cell T {x,y}, Live g a := by
        intro a h
        rcases cell_mem.mp h with rfl|i
        · exact ⟨x,y,xy,rfl⟩
        exact i.2.1
      apply Nat.lt_succ_of_le
      apply local_cost (D := D) f s mat live xy
      intro v w h k
      rw [← tag _ _ h,← tag _ _ xy]
      rcases cell_mem.mp k with e|i
      · rw [e]
      exact i.2.2.symm
    · intro x y z w q
      right
      rcases safe q.a q.b q.c q.d q.e q.f with k|k
      · exact Or.inl (Or.inr ⟨⟨_,_,q.a,rfl⟩,⟨_,_,q.c,rfl⟩,
          (tag _ _ q.a).trans (k.trans (tag _ _ q.c).symm)⟩)
      exact Or.inr (Or.inr ⟨⟨_,_,q.b,rfl⟩,⟨_,_,q.d,rfl⟩,
        (tag _ _ q.b).trans (k.trans (tag _ _ q.d).symm)⟩)
  exact (peel_iff f.sg pe (by decide)).mpr
    ⟨fun _ _ => 0,⟨fun _ => rfl,fun e => False.elim e⟩,fun {_ _ _ _} e => False.elim e⟩

end Quartic
