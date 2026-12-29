import Quartic.SixSafe
namespace Quartic.Six
open Finset Neon B1 Triple
variable {V : Type} {g : V → V → Prop} {p : V}

/-- The gluing on non-star edges follows the original Neon extension argument. -/
theorem star (s : Simple g) (c : V → V → Fin 6) (h : Proper (cut g p) c)
    (t : Safe (cut g p) c) (r : {v // g p v} → Fin 6) (inj : Function.Injective r)
    (miss : ∀ (i : {v // g p v}) z, cut g p i z → c i z ≠ r i)
    (hit : ∀ (i j : {v // g p v}) z, i ≠ j → cut g p i z → cut g p j z → r j = c i z ∨ r i = c j z) :
    Free g 6 := by
  classical
  let f (x y : V) :=
    if i : x = p ∧ g p y then r ⟨y,i.2⟩ else
    if j : y = p ∧ g p x then r ⟨x,j.2⟩ else c x y
  have old (x y) (i : cut g p x y) : f x y = c x y := by simp [f,i.1,i.2.1]
  have px (x) (i : g p x) : f p x = r ⟨x,i⟩ := by simp [f,i]
  have xp (x) (i : g p x) : f x p = r ⟨x,i⟩ := by simp [f,i,s.1 p]
  have away {x y} (i : g p x) (j : cut g p x y) : f x y ≠ f x p := by
    rw [old x y j,xp x i]
    exact miss ⟨x,i⟩ y j
  refine ⟨f,⟨?_,?_⟩,?_⟩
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
  have sq {y z w} (l : Quad g p y z w) :
      f p y = f z w ∨ f y z = f w p := by
    have a : cut g p y z := ⟨(sep s l.a).symm,l.e.symm,l.b⟩
    have b : cut g p w z := ⟨sep s l.d,l.e.symm,s.2 _ _ l.c⟩
    rw [px _ l.a,xp _ (s.2 _ _ l.d),old _ _ a,old _ _ ⟨l.e.symm,b.1,l.c⟩,← h.sym b]
    exact (hit ⟨y,l.a⟩ ⟨w,s.2 _ _ l.d⟩ z (fun e => l.f (congrArg Subtype.val e)) a b).symm.imp_right Eq.symm
  intro x y z w i j l o a b
  have v : Quad g x y z w := ⟨i,j,l,o,a,b⟩
  by_cases X : x = p
  · subst x; exact sq v
  by_cases Y : y = p
  · subst y; exact (sq v.rot).symm.imp_left Eq.symm
  by_cases Z : z = p
  · subst z; exact (sq v.rot.rot).imp Eq.symm Eq.symm
  by_cases W : w = p
  · subst w; exact (sq v.rot.rot.rot).symm.imp_right Eq.symm
  rw [old _ _ ⟨X,Y,i⟩,old _ _ ⟨Z,W,l⟩,old _ _ ⟨Y,Z,j⟩,old _ _ ⟨W,X,o⟩]
  exact t ⟨X,Y,i⟩ ⟨Y,Z,j⟩ ⟨Z,W,l⟩ ⟨W,X,o⟩ a b

/-- Allows arbitrary squares through p. -/
theorem zeroLocal [Fintype V] (s : Simple g) (d : AtMost g 4) (test : Aligned g)
    (one : ∀ x, Poor g x ↔ x = p)
    (all : ∀ x, x ≠ p → ¬ Poor (cut g p) x) : Free g 6 := by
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
  have rich {a b} (h : Rich r a b) : Rich g a.val b.val := by
    obtain ⟨n,x,y,z,i,j,k,l,m,o⟩ := h
    exact ⟨fun t => n (Subtype.ext t),x,y,z,⟨i.1,i.2⟩,⟨j.1,j.2⟩,⟨k.1,k.2⟩,
      fun t => l (Subtype.ext t),fun t => m (Subtype.ext t),fun t => o (Subtype.ext t)⟩
  have ar : Aligned r := by
    constructor
    · intro a b ne S sub
      rw [← card_image_of_injective S (show Function.Injective (fun v : W => v.val) from
        Subtype.val_injective)]
      apply test.1 (show a.val ≠ b.val from fun t => ne (Subtype.ext t))
      intro y i
      obtain ⟨v,m,rfl⟩ := mem_image.mp i
      exact ⟨(sub v m).1,(sub v m).2⟩
    intro x y z a i j k
    have m := test.2 (rich i) (rich j) (show Common g x.val y.val a.val from ⟨k.1,k.2⟩)
    exact ⟨m.1,m.2⟩
  have poles : AllPoles r := by
    intro x
    obtain ⟨y,k,a,b,z,i,j,l,m,n,o⟩ := not_not.mp (all _ x.property)
    refine ⟨⟨y,i.2.1⟩,fun e => k (congrArg Subtype.val e),⟨a,i.1.2.1⟩,⟨b,j.1.2.1⟩,
      ⟨z,l.1.2.1⟩,⟨i.1.2.2,i.2.2.2⟩,⟨j.1.2.2,j.2.2.2⟩,⟨l.1.2.2,l.2.2.2⟩,
      fun e => m (congrArg Subtype.val e),fun e => n (congrArg Subtype.val e),
      fun e => o (congrArg Subtype.val e)⟩
  by_cases no : NoThrough g p
  · obtain ⟨f,h,t⟩ := enlarge (by decide : 5 ≤ 7) (B1.local_five sr dr ar poles)
    let c (x y : V) := if a : x ≠ p ∧ y ≠ p then f ⟨x,a.1⟩ ⟨y,a.2⟩ else 0
    have eq (x y) (u : x ≠ p) (v : y ≠ p) : c x y = f ⟨x,u⟩ ⟨y,v⟩ := by
      simp only [c,dif_pos (And.intro u v)]
    have proper : Proper (cut g p) c := by
      constructor
      · intro x y a
        rw [eq _ _ a.1 a.2.1,eq _ _ a.2.1 a.1]
        exact h.sym a.2.2
      intro x y z a b n
      rw [eq _ _ a.1 a.2.1,eq _ _ b.1 b.2.1] at n
      exact congrArg Subtype.val (h.inj a.2.2 b.2.2 n)
    have safe : Safe (cut g p) c := by
      intro x y z w a b u v n o
      rw [eq _ _ a.1 a.2.1,eq _ _ b.1 b.2.1,eq _ _ u.1 u.2.1,eq _ _ v.1 v.2.1]
      exact t (x := ⟨x,a.1⟩) (y := ⟨y,b.1⟩) (z := ⟨z,u.1⟩) (w := ⟨w,v.1⟩)
        a.2.2 b.2.2 u.2.2 v.2.2 (fun e => n (congrArg Subtype.val e))
        (fun e => o (congrArg Subtype.val e))
    obtain ⟨l,u,v,_⟩ := extendCap s d no proper safe (show Cap g p 4 from d p) (by decide)
    exact singleSix s d (show Free g 7 from ⟨l,u,v⟩).possible one no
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
  obtain ⟨B⟩ := blocks ⟨sr,dr,ar⟩ poles
  have ct : Contacts B incl := by
    refine ⟨?_,?_,fun {a _} e => atCap B (cap a) e⟩
    · intro S
      rw [← card_image_of_injective S (show Function.Injective (fun v : N => v.val) from
        Subtype.val_injective)]
      apply d p
      intro y m
      obtain ⟨z,_,rfl⟩ := mem_image.mp m
      exact z.property
    intro a b e
    apply Subtype.ext
    by_contra ne
    let T := (B.C (incl a)).image (fun v : W => v.val)
    have out : p ∉ T := by
      intro l
      obtain ⟨v,_,i⟩ := mem_image.mp l
      exact v.property i
    have w := test.1 ne (insert p T) (by
      intro z m
      rcases mem_insert.mp m with rfl|l
      · exact ⟨s.2 _ _ a.property,s.2 _ _ b.property⟩
      obtain ⟨v,i,rfl⟩ := mem_image.mp l
      exact ⟨B.edge i,B.edge (e ▸ i : v ∈ B.C (incl b))⟩)
    rw [card_insert_of_not_mem out,show T.card = 3 by
      unfold T
      rw [card_image_of_injective _ (show Function.Injective (fun v : W => v.val) from
        Subtype.val_injective),B.size]] at w
    omega
  have live : ∃ a b, Arrow B incl a b := by
    by_contra none
    apply no
    intro a z b i j u v ne l
    let X : N := ⟨a,i⟩
    let Y : N := ⟨b,s.2 _ _ v⟩
    let Z : W := ⟨z,ne.symm⟩
    rcases ct.shape (show X ≠ Y from fun e => l (congrArg Subtype.val e))
      (show r (incl X) Z from j) (show r (incl Y) Z from s.2 _ _ u) with m|m
    · exact none ⟨X,Y,Z,m⟩
    exact none ⟨Y,X,Z,m⟩
  obtain ⟨h,m,f,ps⟩ := (contactFlow ct).plan live
  obtain ⟨q,i,j,l⟩ := neutral h
  obtain ⟨k,t,lab⟩ := B.label_exists
  have tb : Table B k t incl h m f q := ⟨lab,ct,ps,i,j,l⟩
  let F := Table.col B k t h m q
  let c (x y) := if a : x ≠ p ∧ y ≠ p then F ⟨x,a.1⟩ ⟨y,a.2⟩ else 0
  have eq (x y) (u : x ≠ p) (v : y ≠ p) : c x y = F ⟨x,u⟩ ⟨y,v⟩ := by
    simp [c,dif_pos (And.intro u v)]
  apply star (p := p) s c _ _ (fun a => hi (f a)) (fun _ _ e => ps.inj (hiInj e))
  · intro a z e
    rw [eq _ _ e.1 e.2.1]
    exact tb.clear (i := a) (z := ⟨z,e.2.1⟩) e.2.2
  · intro a b z d u v
    rw [eq _ _ u.1 u.2.1,eq _ _ v.1 v.2.1]
    exact tb.contact (z := ⟨z,u.2.1⟩) d u.2.2 v.2.2
  · constructor
    · intro x y a
      rw [eq _ _ a.1 a.2.1,eq _ _ a.2.1 a.1]
      exact tb.sym _ _
    intro x y z a b n
    rw [eq _ _ a.1 a.2.1,eq _ _ b.1 b.2.1] at n
    exact congrArg Subtype.val (tb.proper.inj a.2.2 b.2.2 n)
  intro x y z w a b u v n o
  rw [eq _ _ a.1 a.2.1,eq _ _ b.1 b.2.1,eq _ _ u.1 u.2.1,eq _ _ v.1 v.2.1]
  have sf : Safe r F := tb.safe
  exact sf (x := ⟨x,a.1⟩) (y := ⟨y,b.1⟩) (z := ⟨z,u.1⟩) (w := ⟨w,v.1⟩)
    a.2.2 b.2.2 u.2.2 v.2.2 (fun e => n (congrArg Subtype.val e))
    (fun e => o (congrArg Subtype.val e))

theorem zero [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p)
    (all : ∀ x, x ≠ p → ¬ Poor (cut g p) x) : Free g 6 :=
  zeroLocal s d (aligns ⟨s,d,av⟩) one all

end Quartic.Six

