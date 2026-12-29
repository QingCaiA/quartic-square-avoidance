import Quartic.PackGlue
namespace Quartic.Pack
open Finset B1 Six Neon Triple
variable {V : Type} {g : V → V → Prop}

/-- Delete all poor vertices simultaneously, taking a genuine induced graph. -/
def Stable (g : V → V → Prop) := AllPoles (base g)

theorem stable_iff (t : Aligned g) : Stable g ↔
    ∀ p, Poor g p → ∀ x, ¬Drops g p x := by
  constructor
  · intro a p w x k
    have l : ¬Poor g x := fun f => f k.1
    obtain ⟨y,d,i,j,h,b,c,e,u,v,n⟩ := a ⟨x,l⟩
    have away (z : Rest g) : z.val ≠ p := fun f => z.property (f.symm ▸ w)
    refine k.2 ⟨y,fun f => d (Subtype.ext f),i,j,h,?_,?_,?_,fun f => u (Subtype.ext f),
      fun f => v (Subtype.ext f),fun f => n (Subtype.ext f)⟩
    · exact ⟨⟨away ⟨x,l⟩,away i,b.1⟩,away y,away i,b.2⟩
    · exact ⟨⟨away ⟨x,l⟩,away j,c.1⟩,away y,away j,c.2⟩
    exact ⟨⟨away ⟨x,l⟩,away h,e.1⟩,away y,away h,e.2⟩
  intro d x
  obtain ⟨y,r⟩ := not_not.mp x.property
  have k : ¬Poor g y := fun h => h ⟨_,r.flip⟩
  have good {z} (e : Common g x y z) : ¬Poor g z :=
    fun p => d z p x ((loss_iff t p r).mpr e)
  obtain ⟨e,i,j,l,u,v,w,b,c,n⟩ := r
  exact ⟨⟨y,k⟩,fun h => e (congrArg Subtype.val h),⟨i,good u⟩,⟨j,good v⟩,⟨l,good w⟩,
    ⟨u.1,u.2⟩,⟨v.1,v.2⟩,⟨w.1,w.2⟩,fun h => b (congrArg Subtype.val h),
    fun h => c (congrArg Subtype.val h),fun h => n (congrArg Subtype.val h)⟩

theorem six [Fintype V] (s : Simple g) (d : AtMost g 4) (test : Aligned g)
    (gap : Spaced g 5) (poles : Stable g) : Free g 6 := by
  classical
  let W := Rest g
  let r := base g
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
  obtain ⟨B⟩ := blocks ⟨sr,dr,ar⟩ poles
  let U (p : Star g) (i : At p) := B.U (port gap s p i)
  have contact (p : Star g) : Contacts B (port gap s p) := by
    let N := At p
    let incl := port gap s p
    have cap (a : N) : Cap r (incl a) 3 := by
      intro S h
      rw [← card_image_of_injective S (show Function.Injective (fun v : W => v.val) from
        Subtype.val_injective)]
      apply capAfter s d a
      intro y i
      obtain ⟨b,m,rfl⟩ := mem_image.mp i
      exact ⟨fun i => (incl a).property (i.symm ▸ p.property),
        fun i => b.property (i.symm ▸ p.property),h _ m⟩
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
    have out : p.val ∉ T := by
      intro l
      obtain ⟨v,_,i⟩ := mem_image.mp l
      exact v.property (i.symm ▸ p.property)
    have w := test.1 ne (insert p.val T) (by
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
  have thin (p : Star g) : Thin (U p) := by
    intro x y z e f i j
    have k := (B.inU e.symm).resolve_left (fun t => i ((contact p).apart t.symm))
    have l := (B.inU f.symm).resolve_left (fun t => j ((contact p).apart t.symm))
    exact (contact p).apart (k.trans l.symm)
  have apart (p q : Star g) (x : At p) (y : At q) (eq : U p x = U q y) : p = q := by
    apply Subtype.ext
    apply Classical.byContradiction
    intro n
    have far := gap p.property q.property n
    rcases B.inU eq with e|e
    · obtain ⟨j,i,_,_,_,_,_⟩ := B.pair (port gap s p x)
      have l := B.edge (e ▸ i : j ∈ B.C (port gap s q y))
      exact (by decide : ¬ 5 ≤ 4) (far 4 ⟨_,x.property,_,B.edge i,_,s.2 _ _ l,_,s.2 _ _ y.property,rfl⟩)
    exact (by decide : ¬ 5 ≤ 3) (far 3 ⟨_,x.property,_,B.edge (B.opposite e).1,
      _,s.2 _ _ y.property,rfl⟩)
  obtain ⟨h,m,f,d',plans⟩ := jointly (u := U) B.simple B.degree
    (fun p => contactFlow (contact p)) thin apart
  choose F ok using plans
  obtain ⟨q,i,j,l⟩ := neutral h
  obtain ⟨k,t,lab⟩ := B.label_exists
  have b : Board B k t h m q := ⟨lab,f,d',i,j,l⟩
  exact glue gap s _ b.proper b.safe F (fun p => (ok p).inj)
    (fun p _ _ e => Board.clear (contact p) (ok p) e)
    (fun p _ _ _ w e a => b.contact (contact p) (ok p) w e a)

theorem classify [Fintype V] (s : Simple g) (d : AtMost g 4)
    (gap : Spaced g 5) (poles : Stable g) :
    (Avoidable g ↔ Aligned g) ∧ (Aligned g ↔ Free g 6) ∧ (Local g 9 ↔ Free g 6) := by
  have pos := fun h => six s d h gap poles
  exact ⟨⟨fun av => aligns ⟨s,d,av⟩,fun t => (pos t).possible⟩,
    ⟨pos,fun h => aligns ⟨s,d,h.possible⟩⟩,
    ⟨fun t => pos (localAligned s d t),fun h => Six.restrict h.possible _⟩⟩
end Quartic.Pack
