import Quartic.Clique
namespace Quartic
open Finset Growth
namespace Exchange

variable {V C : Type} [DecidableEq V] {g : V → V → Prop}
  {R T : Edge V → Edge V → Prop} {F : Edge V → C} {p : C → Prop}

def exclusive (g : V → V → Prop) (R : Edge V → Edge V → Prop) :=
  ∀ ⦃x y z t⦄, Quad g x y z t → R {x,y} {z,t} → ¬R {y,z} {t,x}

def Irreducible (g : V → V → Prop) (R : Edge V → Edge V → Prop) :=
  Layout g R ∧ ∀ T, Layout g T → (∀ ⦃e f⦄, T e f → R e f) → T = R

def sift (g : V → V → Prop) (F : Edge V → C) (p : C → Prop) (e f : Edge V) :=
  e = f ∨ (Reach (Hop g F) e f ∧ p (F e))

def Alternates (g : V → V → Prop) (F : Edge V → C) (p : C → Prop) :=
  ∀ ⦃x y z t⦄, Quad g x y z t → (p (F {x,y}) ↔ ¬p (F {y,z}))

theorem other_side (a : Alternates g F p) : Alternates g F (fun l => ¬p l) :=
  fun {_ _ _ _} h => not_congr (a h)

theorem sift_layout (h : Parallel g (Reach (Hop g F))) (a : Alternates g F p) :
    Layout g (sift g F p) := by
  have eq := hop_equiv g F
  refine ⟨⟨fun e => .inl rfl,?_,?_⟩,?_,?_⟩
  · rintro e f (w|⟨i,j⟩)
    · exact .inl w.symm
    exact .inr ⟨eq.symm i,same_ink i ▸ j⟩
  · rintro e f u (rfl|⟨i,j⟩) t
    · exact t
    rcases t with rfl|⟨k,_⟩
    · exact .inr ⟨i,j⟩
    exact .inr ⟨eq.trans i k,j⟩
  · intro e f w ne
    exact h.1.sep (w.resolve_left ne).1 ne
  intro x y z t q
  by_cases k : p (F {y,z})
  · exact .inr (.inr ⟨h.2 q.rot,k⟩)
  exact .inl (.inr ⟨h.2 q,(a q).mpr k⟩)

theorem sift_only (s : Simple g) (a : Alternates g F p) : exclusive g (sift g F p) := by
  intro x y z t q i j
  exact (a q).mp (i.resolve_left (corner q s)).2 (j.resolve_left (corner q.rot s)).2

variable [Fintype V]

theorem sift_real (h : Parallel g (Reach (Hop g F))) (a : Alternates g F p) :
    Reach (Hop g (cell (sift g F p))) = sift g F p := by
  have l := sift_layout h a
  funext e f
  apply propext
  constructor
  · exact fun r => (related l.eqv).mp (same_ink r)
  rintro (rfl|⟨r,b⟩)
  · exact (hop_equiv _ _).refl _
  have s := hop_equiv g (cell (sift g F p))
  have t := r (fun i => Reach (Hop g (cell (sift g F p))) e i ∧ p (F i)) ⟨s.refl _,b⟩ (by
    intro i j k w
    have v := (related l.eqv).mpr (show sift g F p i j from
      .inr ⟨Reach.step k,w.2⟩)
    exact ⟨s.trans w.1 (Reach.step ⟨v,k.2⟩),k.1 ▸ w.2⟩)
  exact t.1

theorem exact_minimal (a : Layout g R) (one : exclusive g R)
    (real : Reach (Hop g (cell R)) = R) : Irreducible g R := by
  refine ⟨a,?_⟩
  intro T t sub
  funext e f
  apply propext
  refine ⟨fun k => sub k,?_⟩
  intro h
  rw [← real] at h
  apply h (T e) (t.eqv.refl _)
  rintro _ _ ⟨u,x,y,z,w,k,rfl,rfl⟩ v
  exact t.eqv.trans v ((t.cover k).resolve_right (fun b =>
    one k ((related a.eqv).mp u) (sub b)))

theorem sift_minimal (s : Simple g) (h : Parallel g (Reach (Hop g F)))
    (a : Alternates g F p) : Irreducible g (sift g F p) :=
  exact_minimal (sift_layout h a) (sift_only s a) (sift_real h a)

end Exchange
end Quartic

