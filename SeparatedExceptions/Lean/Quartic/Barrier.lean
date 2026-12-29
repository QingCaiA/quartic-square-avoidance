import Quartic.TwoWays
namespace Quartic
open Finset Growth Exchange
namespace Comb
variable {n k : ℕ} {F : Edge (V n) → Label n} {e : Edge (V n)}
  {R : Edge (V n) → Edge (V n) → Prop}

theorem minimum_small (a : Best graph R) (l : Live graph e) :
    (cell R e).card ≤ 73 := by
  obtain ⟨F,f⟩ := coded (n := n)
  have t := both f
  have inc := a.refines t
  have small {b : Edge (V n)} (lb : Live graph b) (w : ¬main (F b)) : (cell R b).card ≤ 2 :=
    le_trans (card_le_card (show cell R b ⊆ cell (Reach (Hop graph F)) b from
      fun _ h => cell_mem.mpr (inc (cell_mem.mp h)))) (short_rail f lb w)
  by_cases big : 73 < (cell R e).card
  · have h : main (F e) := Classical.byContradiction fun w => by
      have := small l w
      omega
    have bound' : (6*2)*(6*2) < 2*((cell R e).card-1) := by omega
    obtain ⟨b,d,s⟩ := (transverse simple bound a l bound').resolve_left (t.clean inc)
    have lb := (rim_mem.mp (charged_rim simple d)).1
    obtain ⟨_,⟨x,y,z,w,p,⟨r,c⟩,rfl,rfl⟩,_⟩ := d
    rw [mem_singleton,mem_singleton] at c
    have m : main (F {x,y}) := by
      by_cases i : ({x,y} : Edge (V n)) = e
      · exact i.symm ▸ h
      have j : ({z,w} : Edge (V n)) = e := Classical.byContradiction fun ne =>
        c (iff_of_false i ne)
      rw [same_ink (inc r),j]
      exact h
    exact False.elim (not_le_of_gt s (small lb ((alt f p).mp m)))
  exact le_of_not_gt big

theorem no_shared (F : Edge (V n) → Label n) {e b : Edge (V n)}
    (h : sift graph F main e b) (k : sift graph F (fun x => ¬main x) e b) : e = b :=
  Classical.byContradiction fun ne => (k.resolve_left ne).2 (h.resolve_left ne).2

/-- Two inclusion-minimal choices on the same avoidable graph. -/
theorem opposite_choices (len : 2*(4*k+1) ≤ n) :
    let g := graph (n := n)
    Simple g ∧ AtMost g 4 ∧ Free g 13 ∧
    ∃ R T : Edge (V n) → Edge (V n) → Prop,
      Irreducible g R ∧ Irreducible g T ∧ exclusive g R ∧ exclusive g T ∧
      Reach (Hop g (cell R)) = R ∧ Reach (Hop g (cell T)) = T ∧
      (∀ e b, R e b → T e b → e = b) ∧
      allBars n ⊆ parts g (cell R) ∧ Family g k n (allBars n) ∧
      (∀ M ∈ allBars n, ∀ N ∈ allBars n, Over support M N) ∧
      ¬Paint support (allBars n) n ∧ (∀ e, Live g e → (cell T e).card ≤ 2) := by
  obtain ⟨F,f⟩ := coded (n := n)
  have h := both f
  have a := alt f
  have b := other_side a
  exact ⟨simple,bound,thirteen,_,_,sift_minimal simple h a,sift_minimal simple h b,
    sift_only simple a,sift_only simple b,sift_real h a,sift_real h b,
    fun _ _ => no_shared F,retained f,old_obstruction f len,(actual_clique f).2,
    too_many _,fun _ l => short_solution f l⟩

theorem not_best (hn : 36 ≤ n) (f : Encoded F) : ¬Best graph (sift graph F main) := by
  intro a
  let i : Fin (n+1) := 0
  have h : bars i ∈ parts graph (cell (sift graph F main)) :=
    retained f (all_mem.mpr ⟨i,rfl⟩)
  have w : bar i (0,0) ∈ bars i := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  obtain ⟨l,eq⟩ := a.actual h w
  have k := minimum_small a l
  rw [eq,bar_count] at k
  omega

end Comb
end Quartic

