import Quartic.NeonLoss
import Quartic.NeonJoin

namespace Quartic.Neon
open Finset Triple B1
variable {V : Type} {g : V → V → Prop} {x y z p : V} {q k : ℕ}
  {c : V → V → Fin q}

def NoThrough (g : V → V → Prop) (p : V) : Prop :=
  ∀ ⦃a z b⦄, g p a → g a z → g z b → g b p → p ≠ z → a ≠ b → False

noncomputable def available (g : V → V → Prop) (p : V) (c : V → V → Fin q)
    (x : {v // g p v}) : Finset (Fin q) := by
  classical
  exact univ.filter fun k => ∀ y, cut g p x y → c x y ≠ k

theorem avail {a : {v // g p v}} {i : Fin q} :
    i ∈ available g p c a ↔ ∀ y, cut g p a y → c a y ≠ i := by
  classical
  simp [available]

def Extends (g : V → V → Prop) (p : V) (c : V → V → Fin q) :=
  ∃ f, Proper g f ∧ Safe g f ∧ ∀ x y, cut g p x y → f x y = c x y

theorem extend_iff [Fintype V] (s : Simple g) (n : NoThrough g p)
    (h : Proper (cut g p) c) (t : Safe (cut g p) c) :
    Extends g p c ↔ ∀ S : Finset {v // g p v}, S.card ≤ (S.biUnion (available g p c)).card := by
  classical
  rw [finite_hall]
  constructor
  · rintro ⟨f,u,_,l⟩
    refine ⟨fun a => f p a,fun a b e => Subtype.ext (u.inj a.property b.property e),?_⟩
    intro a
    apply avail.mpr
    intro y i e
    exact i.2.1 (u.inj i.2.2 (s.2 _ _ a.property)
      ((l _ _ i).trans (e.trans (u.sym a.property))))
  rintro ⟨r,inj,free⟩
  let f (x y : V) :=
    if i : x = p ∧ g p y then r ⟨y,i.2⟩ else
    if j : y = p ∧ g p x then r ⟨x,j.2⟩ else c x y
  have old (x y) (i : cut g p x y) : f x y = c x y := by simp [f,i.1,i.2.1]
  have px (x) (i : g p x) : f p x = r ⟨x,i⟩ := by simp [f,i]
  have xp (x) (i : g p x) : f x p = r ⟨x,i⟩ := by simp [f,i,s.1 p]
  have away {x y} (i : g p x) (j : cut g p x y) : f x y ≠ f x p := by
    rw [old x y j,xp x i]
    exact avail.mp (free ⟨x,i⟩) y j
  refine ⟨f,⟨?_,?_⟩,?_,old⟩
  · intro x y i
    by_cases a : x = p
    · subst x; rw [px _ i,xp _ i]
    by_cases b : y = p
    · subst y; rw [px _ (s.2 _ _ i),xp _ (s.2 _ _ i)]
    have m : cut g p x y := ⟨a,b,i⟩
    rw [old _ _ m,old _ _ ⟨b,a,s.2 _ _ i⟩,h.sym m]
  · intro x y z i j e
    by_cases a : x = p
    · subst x
      rw [px _ i,px _ j] at e
      exact congrArg Subtype.val (inj e)
    by_cases b : y = p
    · subst y
      by_contra k
      exact away (s.2 _ _ i) ⟨a,Ne.symm k,j⟩ e.symm
    by_cases l : z = p
    · subst z
      exact (away (s.2 _ _ j) ⟨a,b,i⟩ e).elim
    have m : cut g p x y := ⟨a,b,i⟩
    have o : cut g p x z := ⟨a,l,j⟩
    rw [old _ _ m,old _ _ o] at e
    exact h.inj m o e
  intro x y z w i j l o a b
  have X : x ≠ p := by rintro rfl; exact n i j l o a b
  have Y : y ≠ p := by rintro rfl; exact n j l o i b a.symm
  have Z : z ≠ p := by rintro rfl; exact n l o i j a.symm b.symm
  have W : w ≠ p := by rintro rfl; exact n o i j l b.symm a
  rw [old _ _ ⟨X,Y,i⟩,old _ _ ⟨Z,W,l⟩,old _ _ ⟨Y,Z,j⟩,old _ _ ⟨W,X,o⟩]
  exact t ⟨X,Y,i⟩ ⟨Y,Z,j⟩ ⟨Z,W,l⟩ ⟨W,X,o⟩ a b

theorem capAfter [Fintype V] (s : Simple g) (d : AtMost g 4) (a : {v // g p v})
    (T : Finset V) (e : ∀ y ∈ T, cut g p a y) : T.card ≤ 3 := by
  classical
  have x := d a (insert p T) (by
    intro y i
    rcases mem_insert.mp i with rfl|j
    · exact s.2 _ _ a.property
    exact (e _ j).2.2)
  rw [card_insert_of_not_mem (show p ∉ T from fun i => (e _ i).2.1 rfl)] at x
  omega

theorem countAvail [Fintype V] (h : Proper (cut g p) c) (a : {v // g p v})
    (T : Finset V) (e : ∀ y, y ∈ T ↔ cut g p a y) :
    (available g p c a).card = q - T.card := by
  classical
  have eq : available g p c a = univ \ T.image (c a) := by
    ext i
    simp only [avail,mem_sdiff,mem_univ,true_and,mem_image,e,not_exists,not_and]
  have inj : Set.InjOn (c a) ↑T := fun _ i _ j h' => h.inj ((e _).mp i) ((e _).mp j) h'
  rw [eq,card_sdiff (subset_univ _),card_image_iff.mpr inj,card_univ,Fintype.card_fin]

theorem listSize [Fintype V] (s : Simple g) (d : AtMost g 4)
    (h : Proper (cut g p) c) (a : {v // g p v}) (rich : ¬Poor (cut g p) a) :
    (available g p c a).card = q - 3 := by
  classical
  obtain ⟨_,r⟩ := not_not.mp rich
  obtain ⟨S,i,j⟩ := r.set
  let T := univ.filter (cut g p a)
  have e (y) : y ∈ T ↔ cut g p a y := by simp [T]
  have lo := card_le_card (show S ⊆ T from fun _ m => (e _).mpr (j _ m).1)
  have hi := capAfter s d a T (fun _ m => (e _).mp m)
  rw [countAvail h a T e,show T.card = 3 by omega]

/-- Every fixed old solution extends once q ≥ degree(p) + 3 and p is on no square.
No richness hypothesis is needed for this direction. -/
theorem extendCap [Fintype V] (s : Simple g) (d : AtMost g 4) (n : NoThrough g p)
    (h : Proper (cut g p) c) (t : Safe (cut g p) c) (b : Cap g p k) (size : k+3 ≤ q) :
    Extends g p c := by
  classical
  apply (extend_iff s n h t).mpr
  intro S
  by_cases ne : S.Nonempty
  · obtain ⟨a,i⟩ := ne
    have l := b (S.image Subtype.val) (by
      intro x m
      obtain ⟨u,_,rfl⟩ := mem_image.mp m
      exact u.property)
    rw [card_image_of_injective _ Subtype.val_injective] at l
    let T := univ.filter (cut g p a)
    have e (y) : y ∈ T ↔ cut g p a y := by simp [T]
    have j := capAfter s d a T (fun _ m => (e _).mp m)
    have r := card_le_card (show available g p c a ⊆ S.biUnion (available g p c) from
      fun _ m => mem_biUnion.mpr ⟨a,i,m⟩)
    rw [countAvail h a T e] at r
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem noLoss (s : Simple g) (h : Aligned g) (q : Poor g p) (n : NoThrough g p) :
    ∀ x, ¬Drops g p x := by
  classical
  intro x k
  obtain ⟨y,r⟩ := k.1
  have i := (loss_iff h q r).mp k
  obtain ⟨a,m,e,_⟩ := third r p p
  exact n (s.2 _ _ i.1) m.1 (s.2 _ _ m.2) i.2 e r.1

/-- B1 is applied to the genuine smaller type. An isolated deleted vertex
would invalidate its all-poles premise. -/
theorem deletedFive [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (all : ∀ x, x ≠ p → ¬ Poor (cut g p) x) : Free (cut g p) 5 := by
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
  obtain ⟨f,u,t⟩ := B1.five sr dr ar poles
  let F (a b : V) := if i : a ≠ p ∧ b ≠ p then f ⟨a,i.1⟩ ⟨b,i.2⟩ else 0
  have eq (a b) (i : a ≠ p) (j : b ≠ p) : F a b = f ⟨a,i⟩ ⟨b,j⟩ := by
    simp only [F,dif_pos (And.intro i j)]
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro x y i
    rw [eq _ _ i.1 i.2.1,eq _ _ i.2.1 i.1]
    exact u.sym i.2.2
  · intro x y z i j e
    rw [eq _ _ i.1 i.2.1,eq _ _ j.1 j.2.1] at e
    exact congrArg Subtype.val (u.inj i.2.2 j.2.2 e)
  intro x y z w i j k l n m
  rw [eq _ _ i.1 i.2.1,eq _ _ k.1 k.2.1,eq _ _ j.1 j.2.1,eq _ _ l.1 l.2.1]
  exact t i.2.2 j.2.2 k.2.2 l.2.2 (fun e => n (congrArg Subtype.val e))
    (fun e => m (congrArg Subtype.val e))

theorem singletonBound [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p) (n : NoThrough g p) (b : Cap g p k)
    (le : 5 ≤ q) (size : k+3 ≤ q) : Free g q := by
  classical
  have z := noLoss s (aligns ⟨s,d,av⟩) ((one p).mpr rfl) n
  have all (x) (i : x ≠ p) : ¬ Poor (cut g p) x := by
    intro m
    have r : ¬Poor g x := fun f => i ((one x).mp f)
    exact z x ⟨not_not.mp r,m⟩
  obtain ⟨c,h,t⟩ := enlarge le (deletedFive s d av all)
  obtain ⟨f,u,v,_⟩ := extendCap s d n h t b size
  exact ⟨f,u,v⟩

end Quartic.Neon
