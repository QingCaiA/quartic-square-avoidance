import Quartic.Twist
namespace Quartic
open Finset Growth
namespace Exchange

variable {V : Type} [DecidableEq V] [Fintype V] {r g : V → V → Prop} {R : Edge V → Edge V → Prop}
  {e f : Edge V} {k j q : ℕ} {M : Part V}

noncomputable def rungAt {n} (L : Strip g n) (i : ℤ) : Edge V :=
  {L.v i false,L.v i true}

noncomputable def radiusCap (j : ℕ) := cap 3 (4*j)

noncomputable def budget (k j : ℕ) :=
  max (palette (4*k)) (3*((6*radiusCap j)*(6*radiusCap j)+2)+1)

/-- A second strip ending on a rail, not using the opposite rail as any rung. -/
def AcrossEnd (g : V → V → Prop) (j : ℕ) (e : Edge V) :=
  ∃ x y z t, Quad g x y z t ∧ (e = {x,y} ∨ e = {z,t}) ∧
    ∃ L : Strip g (4*j+1), LocalWitness j L ∧
      rungAt L (4*j+1 : ℕ) = {y,z} ∧
      ∀ i : ℤ, 0 ≤ i → i ≤ ↑(4*j+1 : ℕ) → rungAt L i ≠ {t,x}

def Guard (g : V → V → Prop) (j : ℕ) (e : Edge V) :=
  Twist g (radiusCap j) e ∨ AcrossEnd g j e

def StrongTip (g : V → V → Prop) (k j : ℕ) (x : V) :=
  ∃ L : Strip g (4*k+1), LocalWitness k L ∧ x ∈ rungAt L (4*k+1 : ℕ) ∧
    ∀ i : ℤ, 0 ≤ i → i ≤ ↑(4*k+1 : ℕ) → Guard g j (rungAt L i)

theorem StrongTip.old {x : V} (p : StrongTip g k j x) : Tip g k x := by
  obtain ⟨L,h,m,_⟩ := p
  exact ⟨L,h,m⟩

theorem budget_right (k j : ℕ) : palette (4*j) ≤ budget k j := by
  refine le_trans ?_ (le_max_right _ _)
  have h (x : ℕ) : x ≤ x*x := by
    cases x with
    | zero => simp
    | succ a => rw [Nat.mul_succ]; omega
  have v := h (6*radiusCap j)
  unfold palette radiusCap at *
  omega

theorem second (u : Critical r q) (sub : Below r g) (a : Best r R) (hj : 1 ≤ j)
    (hq : palette (4*j) ≤ q) (d : charged r R {e} f)
    (sz : radiusCap j < (cell R f).card) : AcrossEnd g j e := by
  have l := (rim_mem.mp (charged_rim u.1 d)).1
  have live : cell R f ∈ parts r (cell R) := by
    unfold parts partOf
    rw [a.real]
    exact mem_image.mpr ⟨f,ed.mpr l,rfl⟩
  obtain ⟨L,endp,all⟩ := part_end (n := 4*j) u.1 u.2.1 a.1.distinct live sz
    (cell_mem.mpr (a.1.eqv.refl f))
  obtain ⟨_,⟨x,y,z,t,p,⟨_,cut⟩,rfl,rfl⟩,no⟩ := d
  rw [mem_singleton,mem_singleton] at cut
  refine ⟨x,y,z,t,⟨sub p.a,sub p.b,sub p.c,sub p.d,p.e,p.f⟩,?_,L.widen sub,
    witness_up sub u hj hq L,endp,?_⟩
  · by_cases h : ({x,y} : Edge V) = e
    · exact .inl h.symm
    exact .inr (Classical.byContradiction fun n => cut (iff_of_false h (Ne.symm n)))
  intro i il ir eq
  have m : rungAt (L.widen sub) i ∈ cell R {y,z} := all i il ir
  rw [eq] at m
  exact no (cell_mem.mp m)

theorem guarded (u : Critical r q) (sub : Below r g) (a : Best r R) (hj : 1 ≤ j)
    (hq : budget k j ≤ q) (m : M ∈ parts r (cell R)) (sz : q ≤ M.card*6)
    (i : e ∈ M) : Guard g j e := by
  classical
  obtain ⟨live,eq⟩ := a.actual m i
  by_cases h : ∃ f, charged r R {e} f ∧ radiusCap j < (cell R f).card
  · obtain ⟨f,b,w⟩ := h
    exact .inr (second u sub a hj ((budget_right k j).trans hq) b w)
  have small (f) (m : charged r R {e} f) : (cell R f).card ≤ radiusCap j :=
    le_of_not_gt fun z => h ⟨f,m,z⟩
  have big : (6*radiusCap j)*(6*radiusCap j) < 2*((cell R e).card-1) := by
    rw [eq]
    unfold budget at hq
    omega
  have clash := (transverse u.1 u.2.1 a live big).resolve_right h
  exact .inl ((twist_of_clash u.1 u.2.1 a live small clash).mono sub)

theorem strengthened (u : Critical r q) (sub : Below r g) (a : Best r R)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hq : budget k j ≤ q) :
    ∃ A ⊆ parts r (cell R), Family g k q A ∧
      (∀ M ∈ A, ∀ e ∈ M, Guard g j e) ∧
      (∀ M ∈ A, ∀ x ∈ support M, StrongTip g k j x) := by
  obtain ⟨A,h,b⟩ := in_every_colouring u sub hk ((le_max_left _ _).trans hq)
    a.1.distinct a.1.safe
  have guard : ∀ M ∈ A, ∀ e ∈ M, Guard g j e :=
    fun M m _ i => guarded u sub a hj hq (h m) (b.size M m) i
  refine ⟨A,h,b,guard,?_⟩
  intro M m x w
  obtain ⟨e,l,n⟩ := in_support.mp w
  obtain ⟨L,p,eq,all⟩ := b.ends M m e l
  change rungAt L (4*k+1 : ℕ) = e at eq
  exact ⟨L,p,eq.symm ▸ n,fun i il ir => guard M m _ (all i il ir)⟩

end Exchange
end Quartic

