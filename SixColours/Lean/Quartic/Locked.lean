import Quartic.RectangleBound
namespace Quartic
open Finset Growth Exchange Joint
namespace Triple

variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {x y a b c : V} {R T : Edge V → Edge V → Prop}

def Lost (R T : Edge V → Edge V → Prop) (e : Edge V) :=
  ∃ f, R e f ∧ ¬T e f

def ThreeCuts (R T : Edge V → Edge V → Prop) :=
  ∃ e f h, ¬R e f ∧ ¬R e h ∧ ¬R f h ∧ Lost R T e ∧ Lost R T f ∧ Lost R T h

theorem stolen (r : Irreducible g R) (t : Layout g T) (bad : ¬Sub R T) :
    ∃ x a y b, Quad g x a y b ∧ R {x,a} {y,b} ∧ ¬T {x,a} {y,b} := by
  by_contra no
  have hold {x a y b} (p : Quad g x a y b) (h : R {x,a} {y,b}) :
      meet R T {x,a} {y,b} :=
    ⟨h,Classical.byContradiction (fun k => no ⟨_,_,_,_,p,h,k⟩)⟩
  have u : Layout g (meet R T) :=
    ⟨common r.1.eqv t.eqv,fun {_ _} h n => r.1.sep h.1 n,
      fun {_ _ _ _} p => (r.1.cover p).imp (hold p) (hold p.rot)⟩
  have e := r.2 _ u fun {_ _} h => h.1
  apply bad
  intro i j h
  exact (show meet R T i j from e.symm ▸ h).2

theorem third (h : Rich g x y) (a b : V) :
    ∃ c, Common g x y c ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨U,m,i⟩ := h.set
  by_contra no
  have sub : U ⊆ {a,b} := by
    intro v p
    by_cases e : a = v
    · exact mem_insert.mpr (.inl e.symm)
    by_cases f : b = v
    · exact mem_insert.mpr (.inr (mem_singleton.mpr f.symm))
    exact (no ⟨v,i v p,e,f⟩).elim
  have j := (card_le_card sub).trans (show ({a,b} : Finset V).card ≤ 2 from card_le_two)
  omega

theorem star (_s : Simple g) (r : Layout g R) (_p : g x a) (_q : g x b) (ne : a ≠ b) :
    ¬R {x,a} {x,b} := by
  intro h
  have j : ({x,a} : Edge V) ≠ {x,b} := fun u => ne (cancel_pair u)
  exact disjoint_left.mp (r.sep h j).2 (show x ∈ ({x,a} : Edge V) by simp) (by simp)

theorem cross (s : Simple g) (r : Layout g R) (i : Common g x y a) (j : Common g x y b)
    (ne : x ≠ y) (d : a ≠ b) : R {x,a} {y,b} ∨ R {x,b} {y,a} := by
  rcases r.cover (i.square j s ne d) with w|w
  · exact .inl w
  rw [pair_comm a y,pair_comm b x] at w
  exact .inr (r.eqv.symm w)

theorem propagate (s : Simple g) (r : Layout g R)
    (i : Common g x y a) (j : Common g x y b) (k : Common g x y c)
    (xy : x ≠ y) (ac : a ≠ c) (bc : b ≠ c) (h : R {x,a} {y,b}) :
    R {x,b} {y,c} ∧ R {x,c} {y,a} := by
  have w := (cross s r j k xy bc).resolve_right
    (fun m => star s r i.1 k.1 ac (r.eqv.trans h (r.eqv.symm m)))
  exact ⟨w,(cross s r i k xy ac).resolve_left
    (fun m => star s r j.2 k.2 bc (r.eqv.trans (r.eqv.symm h) m))⟩

theorem lock_row (s : Simple g) (r : Layout g R) (t : Layout g T)
    (p : Quad g x a y b) (v : Rich g x y)
    (h : R {x,a} {y,b}) (cut : ¬T {x,a} {y,b}) : ThreeCuts R T := by
  have i : Common g x y a := ⟨p.a,s.2 _ _ p.b⟩
  have j : Common g x y b := ⟨s.2 _ _ p.d,p.c⟩
  obtain ⟨c,k,ac,bc⟩ := third v a b
  obtain ⟨w,z⟩ := propagate s r i j k p.e ac bc h
  have rev := (cross s t i j p.e p.f).resolve_left cut
  exact ⟨_,_,_,star s r i.1 j.1 p.f,star s r i.1 k.1 ac,star s r j.1 k.1 bc,
    ⟨_,h,cut⟩,⟨_,w,fun m => star s t i.2 k.2 ac (t.eqv.trans (t.eqv.symm rev) m)⟩,
    ⟨_,z,fun m => star s t j.1 k.1 bc (t.eqv.trans rev (t.eqv.symm m))⟩⟩

theorem locked (s : Simple g) (c : Covered g) (r : Irreducible g R)
    (t : Layout g T) (bad : ¬Sub R T) : ThreeCuts R T := by
  obtain ⟨x,a,y,b,p,h,i⟩ := stolen r t bad
  rcases c p with v|v
  · exact lock_row s r.1 t p v h i
  rw [pair_comm x a,pair_comm y b] at h i
  exact lock_row s r.1 t (p.rev s) v h i

variable [Fintype V]

theorem stable (s : Simple g) (c : Covered g) (r : Irreducible g R)
    (t : Layout g T) (less : (Exchange.pairs T).card < (Exchange.pairs R).card) :
    ThreeCuts R T := by
  apply locked s c r t
  intro h
  exact (not_le_of_gt less) (card_le_card fun _ m => recorded.mpr (h (recorded.mp m)))

end Triple
end Quartic

