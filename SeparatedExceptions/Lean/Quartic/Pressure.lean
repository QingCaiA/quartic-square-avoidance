import Quartic.Supports

namespace Quartic
open Finset Growth

variable {V C : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop} {F : Edge V → C}
  {e f : Edge V} {n k q : ℕ} {A : Finset (Part V)} {M : Part V}

theorem forced_size (s : Simple g) (d : AtMost g 4)
    (sub : A ⊆ parts g F) (u : Tight support A q) (hm : M ∈ A) :
    q ≤ M.card*6 := by
  let B := M.biUnion (rim g)
  have size : B.card ≤ M.card*6 :=
    matching_bound s d le_rfl (fun _ h => (part_on (sub hm) h).1)
  refine (u.pressure hm (B.image (partOf g F)) ?_).trans (card_image_le.trans size)
  rintro N h ne ⟨x,xm,xn⟩
  obtain ⟨e,me,xe⟩ := in_support.mp xm
  obtain ⟨f,mf,xf⟩ := in_support.mp xn
  obtain ⟨a,b⟩ := part_on (sub h) mf
  have fe : f ≠ e := fun eq => disjoint_left.mp
    (part_disjoint (sub hm) (sub h) ne) me (eq ▸ mf)
  exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨e,me,rim_mem.mpr
    ⟨a,fe,not_disjoint_iff.mpr ⟨x,xe,xf⟩⟩⟩,b⟩

namespace Growth
variable {X : Type} [DecidableEq X] [Fintype X] {R : X → X → Prop} {x y z : X}

theorem prepend (h : R x y) (m : z ∈ ball R y n) : z ∈ ball R x (n+1) := by
  induction n generalizing z with
  | zero =>
    rw [ball_zero,mem_singleton] at m
    subst z
    exact advance (by rw [ball_zero]; simp) h
  | succ n ih =>
    rw [ball_step] at m
    rcases mem_union.mp m with a|a
    · exact inside (ih a)
    obtain ⟨v,i,j⟩ := mem_biUnion.mp a
    exact advance (ih i) (to_mem.mp j)

theorem turn_ball (sym : ∀ ⦃i j⦄, R i j → R j i) (m : y ∈ ball R x n) :
    x ∈ ball R y n := by
  induction n generalizing y with
  | zero => simpa [ball_zero,eq_comm] using m
  | succ n ih =>
    rw [ball_step] at m
    rcases mem_union.mp m with a|a
    · exact inside (ih a)
    obtain ⟨v,i,j⟩ := mem_biUnion.mp a
    exact prepend (sym (to_mem.mp j)) (ih i)

theorem turn_shell (sym : ∀ ⦃i j⦄, R i j → R j i) (m : y ∈ shell R x n) :
    x ∈ shell R y n := by
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨turn_ball sym i,fun h => j (turn_ball sym h)⟩

theorem ball_reach (m : y ∈ ball R x n) : Reach R x y := by
  intro P px step
  induction n generalizing y with
  | zero =>
    rw [ball_zero,mem_singleton] at m
    exact m.symm ▸ px
  | succ n ih =>
    rw [ball_step] at m
    rcases mem_union.mp m with a|a
    · exact ih a
    obtain ⟨v,i,j⟩ := mem_biUnion.mp a
    exact step (to_mem.mp j) (ih i)

end Growth

/-- Each edge, not just a selected edge of the part, is an end rung.
All rungs of the strip belong to the same part. -/
theorem part_end (s : Simple g) (d : AtMost g 4) (p : DistinctAt g F)
    (m : M ∈ parts g F) (big : cap 3 n < M.card) (i : e ∈ M) :
    ∃ L : Strip g (n+1), ({L.v (n+1 : ℕ) false,L.v (n+1 : ℕ) true} : Edge V) = e ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ ↑(n+1 : ℕ) → ({L.v j false,L.v j true} : Edge V) ∈ M := by
  obtain ⟨h,eq⟩ := part_on m i
  have sym : ∀ ⦃a b⦄, Hop g F a b → Hop g F b a := fun {_ _} w => w.flip
  have ex : ∃ f, f ∈ shell (Hop g F) e n := by
    by_contra no
    have sub : M ⊆ ball (Hop g F) e n := by
      intro a ha
      rw [← eq] at ha
      exact stopped (fun z k => no ⟨z,k⟩) (cell_mem.mp ha)
    exact (not_le_of_gt big) ((card_le_card sub).trans
      (ball_bound sym (track_degree s p (general_width d))))
  obtain ⟨f,w⟩ := ex
  have fresh := turn_shell sym w
  have r := ball_reach (mem_sdiff.mp w).1
  obtain ⟨L,endp,all⟩ := shell_line s p (live_end h r) fresh
  refine ⟨L,endp,?_⟩
  intro j a b
  rw [← eq,← part_eq ((hop_equiv g F).symm r)]
  exact cell_mem.mpr (ball_reach (all j a b))

/-- Parts meeting a given set can be counted using only stars at that set. -/
theorem stars_bound (s : Simple g) (d : AtMost g 4) (sub : A ⊆ parts g F)
    (B : Finset V) :
    ∃ D : Finset (Part V), D.card ≤ 4*B.card ∧
      ∀ N ∈ A, ∀ x ∈ support N, x ∈ B → N ∈ D := by
  let star := fun x => (nbr g x).image (fun y => partOf g F {x,y})
  refine ⟨B.biUnion star,?_,?_⟩
  · rw [Nat.mul_comm]
    exact card_biUnion_le_card_mul _ _ _ (fun x _ =>
      card_image_le.trans (d x _ (fun _ h => adj.mp h)))
  intro N m x k i
  obtain ⟨e,a,b⟩ := in_support.mp k
  obtain ⟨⟨y,z,j,rfl⟩,eq⟩ := part_on (sub m) a
  refine mem_biUnion.mpr ⟨x,i,?_⟩
  rw [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl
  · exact mem_image.mpr ⟨_,adj.mpr j,eq⟩
  exact mem_image.mpr ⟨_,adj.mpr (s.2 _ _ j),by rw [pair_comm]; exact eq⟩

end Quartic

