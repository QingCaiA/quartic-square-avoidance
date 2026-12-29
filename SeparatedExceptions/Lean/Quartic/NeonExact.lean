import Quartic.Triples
import Quartic.NeonCore
import Quartic.NeonTriangle

namespace Quartic.Neon
open Finset Triple

variable {V : Type} {g : V → V → Prop} {x y : V}

def Poor (g : V → V → Prop) (x : V) : Prop := ¬ ∃ y, Rich g x y

theorem byCount [Fintype V] [DecidableRel g] : Rich g x y ↔ x ≠ y ∧
    2 < (univ.filter fun z => g x z ∧ g y z).card := by
  constructor
  · intro r
    obtain ⟨S,k,l⟩ := r.set
    exact ⟨r.1,lt_of_lt_of_le (show 2 < S.card by omega)
      (card_le_card (fun z m => mem_filter.mpr ⟨mem_univ _,l z m⟩))⟩
  rintro ⟨n,h⟩
  obtain ⟨a,i,b,j,c,k,u,v,w⟩ := two_lt_card.mp h
  exact ⟨n,a,b,c,(mem_filter.mp i).2,(mem_filter.mp j).2,(mem_filter.mp k).2,u,v,w⟩

/-- Walk of exactly n edges, repetitions allowed. -/
noncomputable def Steps (g : V → V → Prop) (n : ℕ) : V → V → Prop :=
  Nat.rec (motive := fun _ => V → V → Prop) (fun x y => x = y)
    (fun _ prev x y => ∃ z, g x z ∧ prev z y) n

def Spaced (g : V → V → Prop) (L : ℕ) : Prop :=
  ∀ ⦃x y⦄, Poor g x → Poor g y → x ≠ y → ∀ n, Steps g n x y → L ≤ n

def ExactSix (g : V → V → Prop) : Prop := ∀ q : ℕ, Free g q ↔ 6 ≤ q

theorem threshold (u : Free g 6) (v : ¬ Free g 5) : ExactSix g := by
  intro q
  refine ⟨fun w => ?_,fun e => enlarge e u⟩
  by_contra l
  exact v (enlarge (by omega) w)

namespace Core

theorem mates : ∀ x y, Rich G x y ↔ x ≠ y ∧ x.val / 3 = y.val / 3 := by
  simp only [byCount]
  decide +kernel

theorem poor : ∀ x, Poor G x ↔ x = 12 := by
  simp only [Poor,mates]
  decide +kernel

theorem commonOne : ∀ y, y ≠ 12 → (univ.filter fun z => G 12 z ∧ G y z).card = 1 := by
  decide +kernel

theorem spaced (L : ℕ) : Spaced G L := by
  intro x y h k ne
  exact (ne ((poor x).mp h |>.trans ((poor y).mp k).symm)).elim

theorem result : Fintype.card Core.V = 13 ∧ Simple G ∧ Degree G 4 ∧
    (∀ x, Poor G x ↔ x = 12) ∧ (∀ L, Spaced G L) ∧ Avoidable G ∧ ExactSix G :=
  ⟨Fintype.card_fin _,simple,degree,poor,spaced,six.possible,threshold six noFive⟩

end Core

namespace Triangle

theorem mates : ∀ x y, Rich G x y ↔ x ≠ y ∧ x.val < 18 ∧ x.val / 3 = y.val / 3 := by
  simp only [byCount]
  decide +kernel

theorem poor : ∀ x, Poor G x ↔ 18 ≤ x.val := by
  simp only [Poor,mates]
  decide +kernel

theorem separated : Spaced G 3 := by
  intro x y i j ne n path
  by_contra e
  have lo : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have no1 : ∀ u v : Triangle.V, 18 ≤ u.val → 18 ≤ v.val → ¬G u v := by decide +kernel
  have no2 : ∀ u v : Triangle.V, 18 ≤ u.val → 18 ≤ v.val → u ≠ v →
      ∀ z, G u z → ¬ G z v := by decide +kernel
  rcases lo with rfl|rfl|rfl
  · exact ne path
  · obtain ⟨z,k,h⟩ := path
    change z = y at h
    subst z
    exact no1 _ _ ((poor _).mp i) ((poor _).mp j) k
  obtain ⟨z,k,w,l,h⟩ := path
  change w = y at h
  subst w
  exact no2 _ _ ((poor _).mp i) ((poor _).mp j) ne z k l

theorem close : ∀ x y, Poor G x → Poor G y → x ≠ y → Steps G 3 x y := by
  have ex (x y) : Steps G 3 x y ↔ ∃ u v, G x u ∧ G u v ∧ G v y := by
    constructor
    · rintro ⟨u,i,v,j,w,k,e⟩
      change w = y at e
      exact ⟨u,v,i,j,e ▸ k⟩
    rintro ⟨u,v,i,j,k⟩
    exact ⟨u,i,v,j,y,k,rfl⟩
  simp only [poor,ex]
  decide +kernel

theorem result : Fintype.card Triangle.V = 21 ∧ Simple G ∧ Degree G 4 ∧
    (∀ x, Poor G x ↔ 18 ≤ x.val) ∧ Spaced G 3 ∧ ¬Spaced G 4 ∧ Avoidable G ∧ ExactSix G := by
  refine ⟨Fintype.card_fin _,simple,degree,poor,separated,?_,six.possible,threshold six noFive⟩
  have i := (poor 18).mpr (by decide)
  have j := (poor 19).mpr (by decide)
  have n : (18 : Triangle.V) ≠ 19 := by decide
  intro h
  exact (by decide : ¬ 4 ≤ 3) (h i j n 3 (close _ _ i j n))

end Triangle
end Quartic.Neon
