import Quartic.Barrier
namespace Quartic
open Finset Growth Exchange
namespace Joint

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {R S T U : Edge V → Edge V → Prop} {e f : Edge V}

def Sub (R S : Edge V → Edge V → Prop) := ∀ ⦃x y⦄, R x y → S x y

def meet (R T : Edge V → Edge V → Prop) (e f : Edge V) := R e f ∧ T e f

def Exact (R S T : Edge V → Edge V → Prop) := meet R T = S

def Double (g : V → V → Prop) (R S : Edge V → Edge V → Prop) :=
  ∃ x y z t, Quad g x y z t ∧ R {x,y} {z,t} ∧ R {y,z} {t,x} ∧
    ¬S {x,y} {z,t} ∧ ¬S {y,z} {t,x}

def ForcePair (g : V → V → Prop) (R S : Edge V → Edge V → Prop) (e f : Edge V) :=
  ∃ x y z t, Quad g x y z t ∧ R {x,y} {z,t} ∧ ¬S {x,y} {z,t} ∧
    e = {y,z} ∧ f = {t,x}

def Repair (g : V → V → Prop) (R S : Edge V → Edge V → Prop) :=
  Reach (fun e f => S e f ∨ ForcePair g R S e f)

def Rejoined (R S U : Edge V → Edge V → Prop) :=
  ∃ e f, R e f ∧ ¬S e f ∧ U e f

omit [DecidableEq V] in
theorem exact_iff (h : Exact R S T) : S e f ↔ R e f ∧ T e f := by
  unfold Exact at h
  rw [← h]
  rfl

theorem pivot (a : Layout g T) (h : Exact R S T) (k : ForcePair g R S e f) : T e f := by
  obtain ⟨x,y,z,t,p,i,j,rfl,rfl⟩ := k
  exact (a.cover p).resolve_left (fun m => j ((exact_iff h).mpr ⟨i,m⟩))

theorem least (a : Layout g T) (h : Exact R S T) : Sub (Repair g R S) T := by
  intro i j m
  exact m (T i) (a.eqv.refl i) fun {_ _} u b =>
    a.eqv.trans b (u.elim (fun k => ((exact_iff h).mp k).2) (fun k => pivot a h k))

theorem necessary (a : Layout g T) (h : Exact R S T) :
    ¬ Double g R S ∧ ¬ Rejoined R S (Repair g R S) ∧ ¬ Clash (Repair g R S) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z,t,p,i,j,b,c⟩
    exact (a.cover p).elim (fun u => b ((exact_iff h).mpr ⟨i,u⟩))
      (fun u => c ((exact_iff h).mpr ⟨j,u⟩))
  · rintro ⟨x,y,i,n,w⟩
    exact n ((exact_iff h).mpr ⟨i,least a h w⟩)
  rintro ⟨x,y,i,n,w⟩
  exact w (a.sep (least a h i) n).2

theorem sym (a : Layout g R) (s : Equivalence S) : Equivalence (Repair g R S) := by
  apply Growth.equiv
  rintro e f (h|⟨x,y,z,t,p,i,j,rfl,rfl⟩)
  · exact .inl (s.symm h)
  exact .inr ⟨_,_,_,_,p.rot.rot,a.eqv.symm i,fun u => j (s.symm u),rfl,rfl⟩

theorem realizes (a : Layout g R) (s : Equivalence S) (sub : Sub S R)
    (no : ¬Rejoined R S (Repair g R S)) (ok : ¬Clash (Repair g R S)) :
    Layout g (Repair g R S) ∧ Exact R S (Repair g R S) := by
  have equiv := sym a s
  have old : Sub S (Repair g R S) := fun {_ _} m => Reach.step (.inl m)
  refine ⟨⟨equiv,?_,?_⟩,?_⟩
  · intro e f u ne
    refine ⟨?_,Classical.byContradiction fun t => ok ⟨_,_,u,ne,t⟩⟩
    by_contra n
    apply ne
    apply u (fun w => e = w) rfl
    intro x y h eq
    subst x
    rcases h with k|⟨_,_,_,_,p,_,_,rfl,rfl⟩
    · exact Classical.byContradiction fun m => n (a.sep (sub k) m).1
    exact (n ⟨_,_,p.b,rfl⟩).elim
  · intro x y z t p
    rcases a.cover p with i|i
    · by_cases b : S {x,y} {z,t}
      · exact .inl (old b)
      exact .inr (Reach.step (.inr ⟨_,_,_,_,p,i,b,rfl,rfl⟩))
    by_cases b : S {y,z} {t,x}
    · exact .inr (old b)
    exact .inl (equiv.symm (Reach.step (.inr ⟨_,_,_,_,p.rot,i,b,rfl,rfl⟩)))
  unfold Exact
  funext e f
  apply propext
  exact ⟨fun h => Classical.byContradiction fun n => no ⟨e,f,h.1,n,h.2⟩,
    fun h => ⟨sub h,old h⟩⟩

/-- Simultaneous cut test. Cutting both witnesses already causes a rejoining. -/
theorem feasible (a : Layout g R) (s : Equivalence S) (sub : Sub S R) :
    (∃ T, Layout g T ∧ Exact R S T) ↔
      ¬Rejoined R S (Repair g R S) ∧ ¬Clash (Repair g R S) := by
  constructor
  · rintro ⟨_,b,h⟩
    exact (necessary b h).2
  exact fun h => ⟨_,realizes a s sub h.1 h.2⟩

omit [DecidableEq V] in
theorem common (a : Equivalence R) (t : Equivalence T) : Equivalence (meet R T) :=
  ⟨fun x => ⟨a.refl x,t.refl x⟩,fun h => ⟨a.symm h.1,t.symm h.2⟩,
    fun i j => ⟨a.trans i.1 j.1,t.trans i.2 j.2⟩⟩

theorem recover (a : Layout g R) (t : Irreducible g T) :
    Repair g R (meet R T) = T := by
  have w := necessary t.1 (show Exact R (meet R T) T from rfl)
  have h := realizes a (common a.eqv t.1.eqv) (fun {_ _} u => u.1) w.2.1 w.2.2
  exact t.2 _ h.1 (least t.1 rfl)

variable [Fintype V]

theorem loss (h : Exact R S U) : Exchange.pairs R \ Exchange.pairs U = Exchange.pairs R \ Exchange.pairs S := by
  classical
  ext p
  rw [mem_sdiff,mem_sdiff,recorded,recorded,recorded,exact_iff h]
  tauto

theorem best_iff (a : Layout g R) : Best g R ↔
    ∀ S, Equivalence S → Sub S R → ¬Rejoined R S (Repair g R S) →
      ¬Clash (Repair g R S) →
      (Exchange.pairs R \ Exchange.pairs S).card ≤ (Exchange.pairs (Repair g R S) \ Exchange.pairs R).card := by
  classical
  constructor
  · intro b S s sub n c
    obtain ⟨t,h⟩ := realizes a s sub n c
    rw [← loss h]
    exact b.balance t
  intro b
  refine ⟨a,?_⟩
  intro T t
  let S := meet R T
  have h : Exact R S T := rfl
  have w := necessary t h
  have k := b S (common a.eqv t.eqv) (fun {_ _} u => u.1) w.2.1 w.2.2
  rw [← loss h] at k
  have inc : Exchange.pairs (Repair g R S) \ Exchange.pairs R ⊆ Exchange.pairs T \ Exchange.pairs R := by
    intro x m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨recorded.mpr (least t h (recorded.mp i)),j⟩
  have v := k.trans (card_le_card inc)
  have u := card_sdiff_add_card_inter (Exchange.pairs R) (Exchange.pairs T)
  have y := card_sdiff_add_card_inter (Exchange.pairs T) (Exchange.pairs R)
  rw [inter_comm] at y
  omega

end Joint
end Quartic

