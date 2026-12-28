import Quartic.Greedy

namespace Quartic
open Finset

variable {V C : Type} {g : V → V → Prop} {d : ℕ}

/-- At a fixed ordered edge xy a square is counted just once, by its
remaining ordered vertices z,w along the cycle x,y,z,w. -/
def Load (g : V → V → Prop) (b : ℕ) :=
  ∀ x y (S : Finset (V × V)), (∀ v ∈ S, Quad g x y v.1 v.2) → S.card ≤ b

def TriangleFree (g : V → V → Prop) :=
  ∀ ⦃x y z⦄, g x y → g y z → ¬ g z x

theorem no_fan (h : TriangleFree g) : NoFan g := by
  intro x y z w u v s t e
  subst v
  exact (h s.a s.b t.d).elim

theorem load_thin [DecidableEq V] (sg : Simple g) (ld : Load g 2) :
    Thin (side (g := g)) := by
  intro e a b c ea eb ec
  obtain ⟨x,y,_,rfl⟩ := live_side ea
  obtain ⟨u,v,r,rfl⟩ := start sg ea
  obtain ⟨z,w,s,rfl⟩ := start sg eb
  obtain ⟨i,j,t,rfl⟩ := start sg ec
  have three := ld x y {(u,v),(z,w),(i,j)} (by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> assumption)
  by_cases f : (u,v) = (z,w)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact Or.inl rfl
  by_cases k : (u,v) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact Or.inr (Or.inl rfl)
  by_cases l : (z,w) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
    exact Or.inr (Or.inr rfl)
  have big : ({(u,v),(z,w),(i,j)} : Finset (V × V)).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,f,k,l,rfl⟩
  omega

theorem select [DecidableEq V] [Fintype V] (sg : Simple g) (ld : Load g 2) :
    ∃ p : Link g → Prop, Choice g p := by
  classical
  letI : Fintype (Link g) := Fintype.ofFinite _
  exact pick _ (width sg) (load_thin sg ld) flip (invol g) (different sg)

theorem lists [DecidableEq V] [Fintype V] [Nonempty C] (sg : Simple g)
    (deg : AtMost g d) (nf : NoFan g) (ld : Load g 2)
    {L : Edge V → Finset C} (ll : LocalLists g d L) :
    ∃ f : V → V → C, Proper g f ∧ Safe g f ∧ ∀ x y, g x y → f x y ∈ L {x,y} := by
  obtain ⟨_,c⟩ := select sg ld
  exact paint sg deg nf c ll

theorem thin_palette [Fintype V] (sg : Simple g) (deg : AtMost g d)
    (nf : NoFan g) (ld : Load g 2) {q} (enough : limit d ≤ q) : Free g q := by
  classical
  have pos : 0 < limit d := Nat.succ_pos _
  letI : NeZero q := ⟨(lt_of_lt_of_le pos enough).ne'⟩
  let L := fun _ : Edge V => (univ : Finset (Fin q))
  have ll : LocalLists g d L := by
    intro a _ B _ _ _ _
    exact ⟨univ,by simpa using enough,fun _ _ => Subset.refl _⟩
  obtain ⟨f,p,s,_⟩ := lists sg deg nf ld ll
  exact ⟨f,p,s⟩

theorem fifteen [Fintype V] (sg : Simple g) (deg : AtMost g 4)
    (nf : NoFan g) (ld : Load g 2) : Free g 15 :=
  thin_palette sg deg nf ld (by decide)

theorem triangle_free [Fintype V] (sg : Simple g) (deg : AtMost g 4)
    (tf : TriangleFree g) (ld : Load g 2) : Free g 15 :=
  fifteen sg deg (no_fan tf) ld

end Quartic
