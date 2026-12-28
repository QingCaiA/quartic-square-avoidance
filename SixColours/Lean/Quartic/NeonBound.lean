import Quartic.NeonL1
import Quartic.NeonExtend

namespace Quartic.Neon
open Finset Triple B1
variable {V : Type} {g : V → V → Prop} {p : V} {q k : ℕ}

/-- B1 is applied to the genuine smaller type. An isolated deleted vertex
would invalidate its all-poles premise. -/
theorem plan [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (all : ∀ x, x ≠ p → ¬ Poor (cut g p) x) (n : NoThrough g p) (le : 5 ≤ q) :
    ∃ c : V → V → Fin q, Proper (cut g p) c ∧ Safe (cut g p) c ∧
      ((∀ a b, available g p c a = available g p c b) →
        ∀ S : Finset {v // g p v}, S.card ≤ 2) := by
  classical
  let W := {x : V // x ≠ p}
  let r : W → W → Prop := fun a b => g a b
  have sr : Simple r := ⟨fun _ => s.1 _,fun _ _ e => s.2 _ _ e⟩
  have dr : AtMost r 4 := by
    intro x S k
    rw [← card_image_of_injective S (show Function.Injective (fun a : W => a.val) from
        Subtype.val_injective)]
    apply d x
    intro y i
    obtain ⟨a,m,rfl⟩ := mem_image.mp i
    exact k _ m
  have ar : Avoidable r := by
    obtain ⟨C,f,u,v⟩ := av
    refine ⟨C,fun a b => f a b,⟨fun {_ _} e => u.sym e,
      fun {_ _ _} i j e => Subtype.ext (u.inj i j e)⟩,?_⟩
    exact fun _ _ _ _ i j k l n m =>
      v i j k l (fun e => n (Subtype.ext e)) (fun e => m (Subtype.ext e))
  have poles : AllPoles r := by
    intro x
    obtain ⟨y,k,a,b,z,i,j,l,m,n,o⟩ := not_not.mp (all _ x.property)
    refine ⟨⟨y,i.2.1⟩,fun e => k (congrArg Subtype.val e),⟨a,i.1.2.1⟩,⟨b,j.1.2.1⟩,
      ⟨z,l.1.2.1⟩,⟨i.1.2.2,i.2.2.2⟩,⟨j.1.2.2,j.2.2.2⟩,⟨l.1.2.2,l.2.2.2⟩,
      fun e => m (congrArg Subtype.val e),fun e => n (congrArg Subtype.val e),
      fun e => o (congrArg Subtype.val e)⟩
  let N := {v // g p v}
  let incl : N → W := fun a => ⟨a.val,fun e => s.1 p (Eq.mp (congrArg (g p) e) a.property)⟩
  have cap (a : N) : Cap r (incl a) 3 := by
    intro S h
    rw [← card_image_of_injective S (show Function.Injective (fun v : W => v.val) from
      Subtype.val_injective)]
    apply capAfter s d a
    intro y i
    obtain ⟨b,m,rfl⟩ := mem_image.mp i
    exact ⟨(incl a).property,b.property,h _ m⟩
  have apart {a b : N} (ne : a ≠ b) : NoCommon r (incl a) (incl b) := by
    intro z i j
    exact n a.property (show g a z from i) (s.2 _ _ j) (s.2 _ _ b.property)
      z.property.symm (fun e => ne (Subtype.ext e))
  have choose : ∃ f : W → W → Fin 5, Proper r f ∧ Safe r f ∧
      ((∀ a b : N, Touch r f (incl a) = Touch r f (incl b)) → ∀ S : Finset N, S.card ≤ 2) := by
    by_cases hi : ∃ S : Finset N, 2 < S.card
    · obtain ⟨S,h⟩ := hi
      obtain ⟨a,_,b,_,c,_,ab,ac,bc⟩ := two_lt_card.mp h
      obtain ⟨f,u,t,j⟩ := three sr dr (aligns ⟨sr,dr,ar⟩) poles _ _ _ (cap a) (cap b) (cap c)
        (apart ab) (apart ac) (apart bc)
      exact ⟨f,u,t,fun e => (j ⟨e a b,e a c⟩).elim⟩
    obtain ⟨f,u,t⟩ := B1.five sr dr ar poles
    exact ⟨f,u,t,fun _ S => le_of_not_gt fun h => hi ⟨S,h⟩⟩
  obtain ⟨f,u,t,bound⟩ := choose
  let F (a b : V) := if i : a ≠ p ∧ b ≠ p then f ⟨a,i.1⟩ ⟨b,i.2⟩ else 0
  have eq (a b) (i : a ≠ p) (j : b ≠ p) : F a b = f ⟨a,i⟩ ⟨b,j⟩ := by
    simp only [F,dif_pos (And.intro i j)]
  let cast : Fin 5 → Fin q := Fin.castLE le
  have inj : Function.Injective cast := fun _ _ e => Fin.ext (congrArg (fun z : Fin q => z.val) e)
  let c (x y) := cast (F x y)
  have exc (a : N) (i) : i ∈ Touch r f (incl a) ↔ cast i ∉ available g p c a := by
    constructor
    · rintro ⟨y,e,rfl⟩ m
      exact avail.mp m y ⟨(incl a).property,y.property,e⟩
        (congrArg cast (eq _ _ (incl a).property y.property))
    intro h
    apply Classical.byContradiction
    intro missing
    apply h
    apply avail.mpr
    intro y j w
    exact missing ⟨⟨y,j.2.1⟩,j.2.2,(eq _ _ j.1 j.2.1).symm.trans (inj w)⟩
  refine ⟨c,⟨?_,?_⟩,?_,?_⟩
  · intro x y i
    apply congrArg cast
    rw [eq _ _ i.1 i.2.1,eq _ _ i.2.1 i.1]
    exact u.sym i.2.2
  · intro x y z i j e
    have e' := inj e
    rw [eq _ _ i.1 i.2.1,eq _ _ j.1 j.2.1] at e'
    exact congrArg Subtype.val (u.inj i.2.2 j.2.2 e')
  · intro x y z w i j k l a b
    apply Or.imp (congrArg cast) (congrArg cast)
    rw [eq _ _ i.1 i.2.1,eq _ _ k.1 k.2.1,eq _ _ j.1 j.2.1,eq _ _ l.1 l.2.1]
    exact t i.2.2 j.2.2 k.2.2 l.2.2 (fun e => a (congrArg Subtype.val e))
      (fun e => b (congrArg Subtype.val e))
  intro same
  apply bound
  intro a b
  ext i
  rw [exc a i,exc b i,same a b]

/-- One poor vertex off all squares. Five for degree at most three,
six in general. The same palette is used for properness and safety. -/
theorem single [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p) (n : NoThrough g p) (b : Cap g p k)
    (le : 5 ≤ q) (size : k+2 ≤ q) : Free g q := by
  classical
  have z := noLoss s (aligns ⟨s,d,av⟩) ((one p).mpr rfl) n
  have all (x) (i : x ≠ p) : ¬ Poor (cut g p) x := by
    intro m
    have r : ¬Poor g x := fun f => i ((one x).mp f)
    exact z x ⟨not_not.mp r,m⟩
  obtain ⟨c,h,t,diff⟩ := plan s d av all n le
  suffices Extends g p c by
    obtain ⟨f,i,j,_⟩ := this
    exact ⟨f,i,j⟩
  apply (extend_iff s n h t).mpr
  let N := {v // g p v}
  have count (a : N) : (available g p c a).card = q - 3 :=
    listSize s d h a (all a (fun e => s.1 p (Eq.mp (congrArg (g p) e) a.property)))
  have cap : (univ : Finset N).card ≤ k := by
    rw [← card_image_of_injective univ (show Function.Injective (fun v : N => v.val) from
      Subtype.val_injective)]
    apply b
    intro x i
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    exact a.property
  intro S
  apply Classical.byContradiction
  intro fail
  let T := S.biUnion (available g p c)
  have sub {a} (i : a ∈ S) : available g p c a ⊆ T :=
    fun _ m => mem_biUnion.mpr ⟨a,i,m⟩
  have too : T.card < S.card := Nat.lt_of_not_ge fail
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < S.card by omega)
  have lo := card_le_card (sub i)
  rw [count] at lo
  have top : S.card ≤ k := (card_le_card (subset_univ S)).trans cap
  have full := eq_of_subset_of_card_le (subset_univ S) (by omega)
  have eq (a : N) : available g p c a = T :=
    eq_of_subset_of_card_le (sub (full.symm ▸ mem_univ a)) (by rw [count]; omega)
  have := diff (fun a b => (eq a).trans (eq b).symm) S
  omega

theorem singleFive [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p) (n : NoThrough g p) (b : Cap g p 3) : Free g 5 :=
  single s d av one n b le_rfl le_rfl

theorem singleSix [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p) (n : NoThrough g p) : Free g 6 :=
  single s d av one n (show Cap g p 4 from d p) (by decide) le_rfl

end Quartic.Neon
