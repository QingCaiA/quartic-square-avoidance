import Quartic.Minimum

namespace Quartic
open Finset Growth
namespace Exchange

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {R T : Edge V → Edge V → Prop} {e f : Edge V} {M X : Part V}

/-- An equality in R cut by the binary partition X. -/
def Broken (R : Edge V → Edge V → Prop) (X : Part V) (e f : Edge V) :=
  R e f ∧ ¬ (e ∈ X ↔ f ∈ X)

/-- The two other edges must be joined if this equality is cut. -/
def Demand (g : V → V → Prop) (R : Edge V → Edge V → Prop) (X : Part V)
    (e f : Edge V) :=
  ∃ x y z t, Quad g x y z t ∧ Broken R X {x,y} {z,t} ∧ e = {y,z} ∧ f = {t,x}

def links (g : V → V → Prop) (R : Edge V → Edge V → Prop) (X : Part V)
    (e f : Edge V) := R e f ∨ Demand g R X e f

def close (g : V → V → Prop) (R : Edge V → Edge V → Prop) (X : Part V) :=
  Reach (links g R X)

def refineAt (T : Edge V → Edge V → Prop) (X : Part V) (e f : Edge V) :=
  T e f ∧ (e ∈ X ↔ f ∈ X)

def Clash (T : Edge V → Edge V → Prop) :=
  ∃ e f, T e f ∧ e ≠ f ∧ ¬Disjoint e f

theorem Demand.rev (d : Demand g R X e f) (a : Equivalence R) : Demand g R X f e := by
  obtain ⟨x,y,z,t,p,⟨m,n⟩,rfl,rfl⟩ := d
  exact ⟨_,_,_,_,p.rot.rot,⟨a.symm m,fun h => n h.symm⟩,rfl,rfl⟩

theorem close_equiv (a : Equivalence R) (g : V → V → Prop) (X : Part V) :
    Equivalence (close g R X) :=
  Growth.equiv fun {_ _} t => Or.imp (fun r => a.symm r) (fun d => d.rev a) t

theorem keep (g : V → V → Prop) (X : Part V) (m : R e f) : close g R X e f :=
  Reach.step (.inl m)

theorem close_live (a : Layout g R) (m : close g R X e f) (ne : e ≠ f) :
    Live g e := by
  by_contra n
  apply ne
  apply m (fun w => e = w) rfl
  intro x y h eq
  subst x
  rcases h with r|⟨i,j,k,l,p,_,rfl,rfl⟩
  · exact Classical.byContradiction fun b => n (a.sep r b).1
  exact (n ⟨_,_,p.b,rfl⟩).elim

theorem diff_edges (s : Simple g) {x y z : V} (e : g x y) (ne : x ≠ z) :
    ({x,y} : Edge V) ≠ {y,z} := by
  intro eq
  have m : x ∈ ({y,z} : Edge V) := eq ▸ mem_insert_self _ _
  rw [mem_insert,mem_singleton] at m
  exact ne (m.resolve_left (sep s e))

theorem repair_layout (s : Simple g) (a : Layout g R)
    (inX : ∀ e ∈ X, ∀ f ∈ X, R e f) (ok : ¬Clash (close g R X)) :
    Layout g (refineAt (close g R X) X) := by
  have b := close_equiv a.eqv g X
  have patch {x y z t} (p : Quad g x y z t) (r : R {x,y} {z,t}) :
      refineAt (close g R X) X {x,y} {z,t} ∨ refineAt (close g R X) X {y,z} {t,x} := by
    by_cases same : ({x,y} : Edge V) ∈ X ↔ ({z,t} : Edge V) ∈ X
    · exact .inl ⟨keep _ _ r,same⟩
    have outside {e : Edge V} (ne : ({x,y} : Edge V) ≠ e) (nd : ¬Disjoint ({x,y} : Edge V) e) :
        e ∉ X := by
      intro k
      have h : R {x,y} e := by
        by_cases l : ({x,y} : Edge V) ∈ X
        · exact inX _ l _ k
        have m : ({z,t} : Edge V) ∈ X := Classical.byContradiction fun v =>
          same (iff_of_false l v)
        exact a.eqv.trans r (inX _ m _ k)
      exact nd (a.sep h ne).2
    have d : Demand g R X {y,z} {t,x} := ⟨_,_,_,_,p,⟨r,same⟩,rfl,rfl⟩
    refine .inr ⟨Reach.step (.inr d),iff_of_false
      (outside (diff_edges s p.a p.e) (not_disjoint_iff.mpr ⟨y,by simp,by simp⟩)) ?_⟩
    exact outside (Ne.symm (diff_edges s p.d p.f.symm))
      (not_disjoint_iff.mpr ⟨x,by simp,by simp⟩)
  refine ⟨⟨fun e => ⟨b.refl e,Iff.rfl⟩,fun h => ⟨b.symm h.1,h.2.symm⟩,
    fun i j => ⟨b.trans i.1 j.1,i.2.trans j.2⟩⟩,?_,?_⟩
  · intro e f h ne
    exact ⟨close_live a h.1 ne,Classical.byContradiction fun t => ok ⟨e,f,h.1,ne,t⟩⟩
  intro x y z t p
  rcases a.cover p with h|h
  · exact patch p h
  exact (patch p.rot h).symm.imp_left (fun m => ⟨b.symm m.1,m.2.symm⟩)

variable [Fintype V]

/-- In a minimum every binary cut pays for its two lost rectangles
of ordered pairs or exposes an incidence clash in the forced closure. -/
theorem cut_law (s : Simple g) (a : Best g R) (i : X ⊆ cell R e) :
    Clash (close g R X) ∨
      2 * (X.card * ((cell R e).card - X.card)) ≤ (pairs (close g R X) \ pairs R).card := by
  classical
  by_cases h : Clash (close g R X)
  · exact .inl h
  right
  let Y := cell R e \ X
  let T := refineAt (close g R X) X
  have co {x y : Edge V} (l : x ∈ cell R e) (r : y ∈ cell R e) : R x y :=
    a.1.eqv.trans (a.1.eqv.symm (cell_mem.mp l)) (cell_mem.mp r)
  have p : Layout g T := repair_layout s a.1 (fun _ l _ r => co (i l) (i r)) h
  have loss : X ×ˢ Y ∪ Y ×ˢ X ⊆ pairs R \ pairs T := by
    intro z hz
    rcases mem_union.mp hz with f|f
    · obtain ⟨x,y⟩ := mem_product.mp f
      obtain ⟨j,k⟩ := mem_sdiff.mp y
      exact mem_sdiff.mpr ⟨recorded.mpr (co (i x) j),fun m => k ((recorded.mp m).2.mp x)⟩
    obtain ⟨x,y⟩ := mem_product.mp f
    obtain ⟨j,k⟩ := mem_sdiff.mp x
    exact mem_sdiff.mpr ⟨recorded.mpr (co j (i y)),fun m => k ((recorded.mp m).2.mpr y)⟩
  have dis : Disjoint (X ×ˢ Y) (Y ×ˢ X) := disjoint_left.mpr fun _ l r =>
    (mem_sdiff.mp (mem_product.mp r).1).2 (mem_product.mp l).1
  have gain : pairs T \ pairs R ⊆ pairs (close g R X) \ pairs R :=
    fun _ m => mem_sdiff.mpr ⟨recorded.mpr (recorded.mp (mem_sdiff.mp m).1).1,
      (mem_sdiff.mp m).2⟩
  have v := (card_le_card loss).trans ((a.balance p).trans (card_le_card gain))
  rw [card_union_of_disjoint dis,card_product,card_product,Nat.mul_comm Y.card,
    ← Nat.two_mul] at v
  unfold Y at v
  rw [card_sdiff i] at v
  exact v

end Exchange
end Quartic

