import Quartic.Exclusive
namespace Quartic
open Finset Growth Exchange
namespace Comb

variable {n k : ℕ} {F : Edge (V n) → Label n} {e : Edge (V n)}

def main (l : Label n) := l.2 = ∅

theorem alt (f : Encoded F) : Alternates graph F main := by
  intro x y z t h
  unfold main
  rw [f.1 _ _ h.a,f.1 _ _ h.b]
  exact (colours h).2

theorem retained (f : Encoded F) :
    allBars n ⊆ parts graph (cell (sift graph F main)) := by
  intro M h
  obtain ⟨i,rfl⟩ := all_mem.mp h
  let e := bar i (0,0)
  have same : partOf graph (cell (sift graph F main)) e = bars i := by
    unfold partOf
    rw [sift_real (both f) (alt f),← actual f i]
    ext b
    rw [cell_mem]
    change sift graph F main e b ↔ b ∈ cell (Reach (Hop graph F)) e
    rw [cell_mem]
    constructor
    · rintro (rfl|h)
      · exact (hop_equiv _ _).refl _
      exact h.1
    intro l
    exact .inr ⟨l,by unfold e main; rw [bar_colour f]⟩
  rw [← same]
  have add {W C : Type} [DecidableEq W] [Fintype W]
      {g : W → W → Prop} {l : Edge W → C} {u : Edge W} (h : Live g u) :
      partOf g l u ∈ parts g l := mem_image.mpr ⟨u,ed.mpr h,rfl⟩
  exact add (bar_live _ _)

noncomputable def rowEdge (i : Fin (n+1)) (a b : B n) (v : Fin 2) : Edge (V n) :=
  {put i (a,v),put i (b,v)}

private theorem match_mark {a b c d : B n} (ne : a ≠ b)
    (m : mark a b = mark c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have p : c ≠ d := fun h => ne (zero_mark.mp (m.trans (zero_mark.mpr h)))
  simp only [mark,if_neg ne,if_neg p] at m
  have l : a ∈ ({c,d} : Finset (B n)) := m ▸ mem_insert_self _ _
  have r : b ∈ ({c,d} : Finset (B n)) := m ▸ (by simp : b ∈ ({a,b} : Finset (B n)))
  simp only [mem_insert,mem_singleton] at l r
  rcases l with h|h <;> rcases r with k|k
  · exact (ne (h.trans k.symm)).elim
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨h,k⟩
  exact (ne (h.trans k.symm)).elim

theorem short_rail (f : Encoded F) (l : Live graph e) (h : ¬main (F e)) :
    (cell (Reach (Hop graph F)) e).card ≤ 2 := by
  obtain ⟨x,y,⟨i,p,q,a,rfl,rfl⟩,rfl⟩ := l
  let U : Finset (Edge (V n)) := {rowEdge i p.1 q.1 0,rowEdge i p.1 q.1 1}
  unfold main at h
  rw [f.1 _ _ (edge i a),read_pair _ a] at h
  have ne : p.1 ≠ q.1 := fun eq => h (zero_mark.mpr eq)
  apply le_trans _ (show U.card ≤ 2 from card_le_two)
  apply card_le_card
  intro b m
  have k := cell_mem.mp m
  have v := same_ink k
  obtain ⟨x,y,⟨j,u,w,t,rfl,rfl⟩,rfl⟩ :=
    live_end (show Live graph _ from ⟨_,_,edge i a,rfl⟩) k
  rw [f.1 _ _ (edge i a),f.1 _ _ (edge j t),read_pair _ a,read_pair _ t] at v
  obtain ⟨rfl,r⟩ := Prod.mk.inj v
  have z : u.2 = w.2 := (t.resolve_left (fun l => h (r.trans (zero_mark.mpr l.1)))).2.1
  have each (d : Fin 2) : rowEdge i p.1 q.1 d ∈ U := by
    rcases show d = 0 ∨ d = 1 by omega with rfl|rfl <;> simp [U]
  rcases match_mark ne r with ⟨l,b⟩|⟨l,b⟩
  · have k := each u.2
    unfold rowEdge at k
    rw [l,b,show (w.1,u.2) = w from Prod.ext rfl z] at k
    exact k
  have k := each u.2
  unfold rowEdge at k
  rw [l,b,show (w.1,u.2) = w from Prod.ext rfl z,pair_comm] at k
  exact k

theorem short_solution (f : Encoded F) (l : Live graph e) :
    (cell (sift graph F (fun x => ¬main x)) e).card ≤ 2 := by
  by_cases h : main (F e)
  · apply le_trans _ (show ({e} : Finset (Edge (V n))).card ≤ 2 by simp)
    apply card_le_card
    intro b m
    exact mem_singleton.mpr ((cell_mem.mp m).resolve_right (fun t => t.2 h)).symm
  apply le_trans _ (short_rail f l h)
  apply card_le_card
  intro b m
  rcases cell_mem.mp m with rfl|p
  · exact cell_mem.mpr ((hop_equiv _ _).refl _)
  exact cell_mem.mpr p.1

theorem thirteen : Free (graph (n := n)) 13 := by
  obtain ⟨F,h⟩ := coded (n := n)
  exact (sift_layout (both h) (other_side (alt h))).compress simple bound
    (m := 2) (fun _ i => short_solution h i)

end Comb
end Quartic

