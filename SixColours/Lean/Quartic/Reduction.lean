import Quartic.Block
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g r t : V → V → Prop}
  {a b : V} {q : ℕ}

/-- Chains may be arbitrarily long. All intermediate graphs use the same
vertex set. Each step is checked in the graph immediately before deletion. -/
inductive Reduces : (V → V → Prop) → (V → V → Prop) → Prop where
  | refl (g : V → V → Prop) : Reduces g g
  | step {g r t : V → V → Prop} {T : Edge V → Edge V → Prop}
      (h : Peel g r T 15) (next : Reduces r t) : Reduces g t

def Resolved (g : V → V → Prop) := ∃ r, Reduces g r ∧ CoreFree r

theorem base_case (u : CoreFree g) : Resolved g := ⟨g,.refl g,u⟩

theorem absorb (sg : Simple g) (deg : AtMost g 4) (l : Layer g r t)
    (nf : NoFan t) (ld : Load t 2) (old : Resolved r) : Resolved g := by
  obtain ⟨_,u⟩ := thin_layer sg deg l nf ld (q := 15) (by decide)
  obtain ⟨z,v,w⟩ := old
  exact ⟨z,.step u v,w⟩

theorem reduction_extension (sg : Simple g) (u : Reduces g r) (hq : 15 ≤ q)
    {c : V → V → Fin q} (p : Proper r c) (s : Safe r c) :
    ∃ f : V → V → Fin q, Proper g f ∧ Safe g f ∧ ∀ x y, r x y → f x y = c x y := by
  induction u with
  | refl => exact ⟨c,p,s,fun _ _ _ => rfl⟩
  | @step G R H T l next ih =>
    obtain ⟨w,h,k,e⟩ := ih l.base p s
    have tq : Peel G R T q := { l with
      cost := fun a b d => lt_of_lt_of_le (l.cost a b d) hq }
    obtain ⟨z,a,b,i⟩ := extend sg tq (by omega) h k
    have sub {M N : V → V → Prop} (chain : Reduces M N) : Below N M := by
      clear ih
      induction chain with
      | refl => exact fun {_ _} m => m
      | step t _ ind => exact fun {_ _} m => t.sub (ind m)
    exact ⟨z,a,b,fun x y d => (i x y (sub next d)).trans (e x y d)⟩

theorem traces (sg : Simple g) (u : Reduces g r) : Below r g ∧ Simple r := by
  induction u with
  | refl => exact ⟨fun {_ _} h => h,sg⟩
  | step l _ ih =>
    obtain ⟨s,t⟩ := ih l.base
    exact ⟨fun {_ _} h => l.sub (s h),t⟩

theorem reduction_iff (sg : Simple g) (u : Reduces g r) (hq : 15 ≤ q) :
    Free g q ↔ Free r q := by
  constructor
  · rintro ⟨c,p,s⟩
    exact ⟨c,restrict (traces sg u).1 p s⟩
  · rintro ⟨c,p,s⟩
    obtain ⟨f,k,l,_⟩ := reduction_extension sg u hq p s
    exact ⟨f,k,l⟩

theorem resolved_iff (sg : Simple g) (deg : AtMost g 4) (u : Resolved g) :
    (Avoidable g ↔ NoFour g) ∧ (Free g 15 ↔ NoFour g) ∧ (Forces g ↔ ¬NoFour g) := by
  obtain ⟨z,k,l⟩ := u
  obtain ⟨lo,sz⟩ := traces sg k
  have d : AtMost z 4 := fun x A h => deg x A (fun _ a => lo (h _ a))
  have pos (m : NoFour g) : Free g 15 := by
    apply (reduction_iff sg k le_rfl).mpr
    apply enlarge (show 13 ≤ 15 by decide)
    exact (classification sz d l).2.1.mpr (fun {_ _} ne S h =>
      m ne S (fun x hx => ⟨lo (h x hx).1,lo (h x hx).2⟩))
  have e : Avoidable g ↔ NoFour g := ⟨columns sg,fun m => (pos m).possible⟩
  exact ⟨e,⟨fun h => columns sg h.possible,pos⟩,by rw [← e,← neg_forces,not_not]⟩

/-- Equality is as edge relations. On its support the only minimal
forcing graph of a resolved host of degree at most four is K₂,₄. -/
theorem minimal_iff (sg : Simple g) (deg : AtMost g 4) (u : Resolved g) :
    Minimal g ↔ ∃ a b U, Four a b U ∧ g = Block a b U := by
  constructor
  · rintro ⟨_,f,m⟩
    obtain ⟨a,b,U,k,h⟩ := (four_iff sg).mp ((resolved_iff sg deg u).2.2.mp f)
    refine ⟨a,b,U,k,?_⟩
    funext x y
    apply propext
    refine ⟨fun e => ?_,fun e => h e⟩
    exact Classical.byContradiction fun n => neg_forces.mpr (m _ k.sg h ⟨x,y,e,n⟩) k.forces
  rintro ⟨a,b,U,k,rfl⟩
  exact k.minimal

end Quartic
