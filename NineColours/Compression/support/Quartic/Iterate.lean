import Quartic.Leaves
namespace Quartic.Fan
open Finset
variable {V : Type} [Fintype V] {g r : V → V → Prop} {x i j k a b : V}

def Sub (r g : V → V → Prop) := ∀ ⦃x y⦄, r x y → g x y

theorem anglesSub (c : Sub r g) (x : V) : angles r x ⊆ angles g x := by
  rintro ⟨i,j⟩ m
  obtain ⟨p,t⟩ := angle.mp m
  exact angle.mpr ⟨p,c t.left,c t.right,c t.first,c t.second,t.ne,t.out⟩

theorem weaker (c : Sub r g) (l : Limit g) : Limit r := by
  intro x i y w
  have sub : along r x i ⊆ along g x i := by
    intro j t
    exact along_mem.mpr (angle.mp (anglesSub c x (angle.mpr (along_mem.mp t))))
  exact (Nat.add_le_add (card_le_card (anglesSub c x)) (card_le_card (anglesSub c i))).trans
    (l x i (c y) (w.trans (card_le_card sub)))

def Keeps (g r : V → V → Prop) :=
  Simple r ∧ Sub r g ∧ ∀ q, 25 ≤ q → (Free g q ↔ Free r q)

noncomputable def active (r : V → V → Prop) : Finset V := by
  classical
  exact univ.filter fun x => ∃ y, r x y

theorem act : x ∈ active r ↔ ∃ y, r x y := by classical simp [active]

theorem strict (e : r x i) : (active (dropAt r x)).card < (active r).card := by
  apply card_lt_card
  refine ⟨?_,fun y => ?_⟩
  · intro u a'
    obtain ⟨v,d⟩ := act.mp a'
    exact act.mpr ⟨v,d.1⟩
  obtain ⟨_,t⟩ := act.mp (y (act.mpr ⟨i,e⟩))
  exact t.2.1 rfl

def LocalStop (r : V → V → Prop) : Prop :=
  ∀ x i, r x i → Hub r x → ∀ j, BoundAt r x j → ¬(Once r x j ∨ Leaves r x j)

/-- One subgraph keeps every requested threshold simultaneously. -/
theorem reduce (s : Simple g) (d : AtMost g 4) (nt : Unique g) (nc : ∀ x, NoK4At g x)
    (lim : Limit g) :
    ∃ r, Keeps g r ∧ Limit r ∧ (∀ x, (angles r x).card ≠ 12) ∧ LocalStop r := by
  classical
  let H (n : ℕ) := ∃ r, Keeps g r ∧ (active r).card = n
  have has : ∃ n, H n := ⟨_,g,⟨s,fun {_ _} => id,fun _ _ => Iff.rfl⟩,rfl⟩
  obtain ⟨r,y,b'⟩ := Nat.find_spec has
  have md : AtMost r 4 := fun v S o => d v S fun u m => y.2.1 (o u m)
  have mu : Unique r := by
    intro a b i j k no e f h m n z
    exact nt no (y.2.1 e) (y.2.1 f) (y.2.1 h) (y.2.1 m) (y.2.1 n) (y.2.1 z)
  have nk (x) : NoK4At r x := fun {_ _ _} e f h m n z =>
    nc x (y.2.1 e) (y.2.1 f) (y.2.1 h) (y.2.1 m) (y.2.1 n) (y.2.1 z)
  have small := weaker y.2.1 lim
  have stop {x i} (e : r x i) (p : ∀ q, 25 ≤ q → (Free r q ↔ Free (dropAt r x) q)) :
      False := by
    have keep : Keeps g (dropAt r x) :=
      ⟨⟨fun _ f => y.1.1 _ f.1,fun _ _ => back y.1⟩,
        fun {_ _} u => y.2.1 u.1,fun q hq => (y.2.2 q hq).trans (p q hq)⟩
    have ol := strict e
    rw [b'] at ol
    exact Nat.find_min has ol ⟨_,keep,rfl⟩
  refine ⟨r,y,small,?_,?_⟩
  · intro x six
    obtain ⟨i,w⟩ := card_pos.mp (show 0 < (nb r x).card by rw [(saturated md six).1];decide)
    exact stop (nb_mem.mp w) (fun _ => eraseSix y.1 md mu (nk x) small six)
  intro x i e h j c cond
  exact stop e (fun _ hq => prune h md hq c cond)

end Quartic.Fan
