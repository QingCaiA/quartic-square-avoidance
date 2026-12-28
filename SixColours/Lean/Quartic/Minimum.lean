import Quartic.Result

namespace Quartic
open Finset Growth
namespace Exchange

variable {V C : Type} [DecidableEq V] {g : V → V → Prop}
  {R T : Edge V → Edge V → Prop} {e f : Edge V} {F : Edge V → C}

/-- A partition into matchings covering the squares. Nonedges are isolated. -/
structure Layout (g : V → V → Prop) (R : Edge V → Edge V → Prop) : Prop where
  eqv : Equivalence R
  sep : ∀ ⦃e f⦄, R e f → e ≠ f → Live g e ∧ Disjoint e f
  cover : ∀ ⦃x y z t⦄, Quad g x y z t → R {x,y} {z,t} ∨ R {y,z} {t,x}

theorem track_layout (p : DistinctAt g F) (t : Safe g (fun x y => F {x,y})) :
    Layout g (Reach (Hop g F)) := by
  refine ⟨hop_equiv g F,?_,?_⟩
  · intro a b h ne
    have i := other_live h ne
    exact ⟨i,Classical.byContradiction fun z => p a b i (live_end i h) ne z (same_ink h)⟩
  intro x y z w b
  rcases t b.a b.b b.c b.d b.e b.f with h|h
  · exact .inl (Reach.step ⟨h,_,_,_,_,b,rfl,rfl⟩)
  exact .inr (Reach.step ⟨h,_,_,_,_,b.rot,rfl,rfl⟩)

theorem layout_exists (s : Simple g) (av : Avoidable g) :
    ∃ R, Layout g R := by
  obtain ⟨D,c,p,t⟩ := av
  rcases isEmpty_or_nonempty V with h|h
  · exact ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
      fun {_ _} a b => False.elim (b a),fun {x _ _ _} => isEmptyElim x⟩
  obtain ⟨x⟩ := h
  letI : Nonempty D := ⟨c x x⟩
  obtain ⟨f,m,k⟩ := encode s p
  refine ⟨_,track_layout (F := f) k ?_⟩
  intro a b j w i l o v r u
  change f {a,b} = f {j,w} ∨ f {b,j} = f {w,a}
  rw [m _ _ i,m _ _ l,m _ _ o,m _ _ v]
  exact t i l o v r u

variable [Fintype V]

noncomputable def pairs (R : Edge V → Edge V → Prop) : Finset (Edge V × Edge V) := by
  classical exact univ.filter fun x => R x.1 x.2

omit [DecidableEq V] in
theorem recorded {x : Edge V × Edge V} : x ∈ pairs R ↔ R x.1 x.2 := by
  classical simp [pairs]

def Best (g : V → V → Prop) (R : Edge V → Edge V → Prop) :=
  Layout g R ∧ ∀ T, Layout g T → (pairs R).card ≤ (pairs T).card

theorem best_exists (s : Simple g) (av : Avoidable g) : ∃ R, Best g R := by
  classical
  obtain ⟨T,h⟩ := layout_exists s av
  let P (n : ℕ) := ∃ R, Layout g R ∧ (pairs R).card = n
  have ex : ∃ n, P n := ⟨_,T,h,rfl⟩
  obtain ⟨R,i,m⟩ := Nat.find_spec ex
  exact ⟨R,i,fun S k => m.symm ▸ Nat.find_min' ex
    (show P (pairs S).card from ⟨S,k,rfl⟩)⟩

omit [DecidableEq V] in
theorem related (a : Equivalence R) : cell R e = cell R f ↔ R e f := by
  constructor
  · intro h
    have b : f ∈ cell R e := h.symm ▸ cell_mem.mpr (a.refl f)
    exact cell_mem.mp b
  intro h
  ext x
  rw [cell_mem,cell_mem]
  exact ⟨a.trans (a.symm h),a.trans h⟩

theorem Layout.distinct (a : Layout g R) : DistinctAt g (cell R) :=
  fun _ _ _ _ ne nd eq => nd (a.sep ((related a.eqv).mp eq) ne).2

theorem Layout.safe (a : Layout g R) : Safe g (fun x y => cell R {x,y}) := by
  intro x y z t i j k l m n
  exact (a.cover (show Quad g x y z t from ⟨i,j,k,l,m,n⟩)).imp
    (related a.eqv).mpr (related a.eqv).mpr

theorem Layout.live (a : Layout g R) (i : Live g e) (m : f ∈ cell R e) : Live g f := by
  by_cases ne : f = e
  · exact ne.symm ▸ i
  exact (a.sep (a.eqv.symm (cell_mem.mp m)) ne).1

/-- A minimum has no spurious coincidences between separate tracks. -/
theorem Best.real (a : Best g R) : Reach (Hop g (cell R)) = R := by
  have sub : pairs (Reach (Hop g (cell R))) ⊆ pairs R := by
    intro x i
    exact recorded.mpr ((related a.1.eqv).mp (same_ink (recorded.mp i)))
  have eq := eq_of_subset_of_card_le sub (a.2 _ (track_layout a.1.distinct a.1.safe))
  funext e f
  apply propext
  exact (recorded (x := (e,f))).symm.trans (by rw [eq]; exact recorded)

theorem Best.actual (a : Best g R) {M : Part V} (m : M ∈ parts g (cell R)) (i : e ∈ M) :
    Live g e ∧ cell R e = M := by
  obtain ⟨h,w⟩ := part_on m i
  unfold partOf at w
  rw [a.real] at w
  exact ⟨h,w⟩

/-- Changes are counted as ordered pairs. -/
theorem Best.balance (a : Best g R) (b : Layout g T) :
    (pairs R \ pairs T).card ≤ (pairs T \ pairs R).card := by
  classical
  have h := a.2 _ b
  have m := card_sdiff_add_card_inter (pairs R) (pairs T)
  have n := card_sdiff_add_card_inter (pairs T) (pairs R)
  rw [inter_comm] at n
  omega

end Exchange
end Quartic

