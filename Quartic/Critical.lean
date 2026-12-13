import Quartic.Obstruction
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop} {q : ℕ}

/-- Minimal for failure at q, with unrestricted avoidance still possible. -/
def Critical (g : V → V → Prop) (q : ℕ) :=
  Simple g ∧ AtMost g 4 ∧ Avoidable g ∧ ¬Free g q ∧
    ∀ r, Simple r → Below r g → (∃ x y, g x y ∧ ¬r x y) → Free r q

omit [DecidableEq V] in
theorem extract (sg : Simple g) (deg : AtMost g 4) (av : Avoidable g) (big : ¬Free g q)
    : ∃ r, Below r g ∧ Critical r q := by
  classical
  let P (n : ℕ) := ∃ r, Simple r ∧ Below r g ∧ ¬ Free r q ∧ (edges r).card = n
  have ex : ∃ n, P n := ⟨_,g,sg,fun {_ _} e => e,big,rfl⟩
  obtain ⟨r,s,b,n,m⟩ := Nat.find_spec ex
  obtain ⟨C,c,p,h⟩ := av
  refine ⟨r,b,s,fun x T t => deg x T (fun _ i => b (t _ i)),
    ⟨C,c,restrict b p h⟩,n,?_⟩
  rintro t st k ⟨x,y,e,w⟩
  apply Classical.byContradiction
  intro no
  have lt : edges t ⊂ edges r := by
    refine (ssubset_iff_of_subset ?_).mpr ⟨{x,y},ed.mpr ⟨x,y,e,rfl⟩,
      fun a => w ((live_pair st).mp (ed.mp a))⟩
    intro a ha
    obtain ⟨i,j,u,rfl⟩ := ed.mp ha
    exact ed.mpr ⟨i,j,k u,rfl⟩
  have le := Nat.find_min' ex
    (show P (edges t).card from ⟨t,st,fun {_ _} d => b (k d),no,rfl⟩)
  rw [← m] at le
  exact (not_le_of_gt (card_lt_card lt)) le

/-- Every nonempty part separated from the rest at the level of squares
must itself contain either a fan or an edge in at least three squares. -/
theorem residual (u : Critical g q) (l : 15 ≤ q) :
    NoFour g ∧ ¬Resolved g ∧ ¬CoreFree g ∧
    (∀ r t, Layer g r t → (∃ x y, t x y) → ¬NoFan t ∨ ¬Load t 2) ∧
    (∀ r, Reduces g r → g = r) := by
  obtain ⟨sg,deg,av,no,small⟩ := u
  have nf := columns sg av
  have unresolved : ¬Resolved g := fun k =>
    no (enlarge l ((resolved_iff sg deg k).2.1.mpr nf))
  refine ⟨nf,unresolved,fun h => unresolved (base_case h),?_,?_⟩
  · rintro r t layer ⟨x,y,e⟩
    have rr := small r layer.old (fun {_ _} a => (layer.split _ _).mpr (Or.inl a))
      ⟨x,y,(layer.split _ _).mpr (Or.inr e),layer.dis e⟩
    by_cases h : NoFan t
    · right
      intro ld
      obtain ⟨c,p,s⟩ := rr
      obtain ⟨d,a,b,_⟩ := layer_extension sg deg layer h ld l p s
      exact no ⟨d,a,b⟩
    exact Or.inl h
  intro r k
  obtain ⟨b,s⟩ := traces sg k
  funext x y
  apply propext
  refine ⟨fun e => ?_,fun e => b e⟩
  exact Classical.byContradiction fun h =>
    no ((reduction_iff sg k l).mpr (small r s b ⟨x,y,e,h⟩))

end Quartic
