import Quartic.ChainInk
namespace Quartic
open Finset Growth Exchange Triple
namespace Links
variable {V : Type} {g : V → V → Prop}
  {x y z a b : V} {A B : Finset V}

structure Valid (g : V → V → Prop) : Prop where
  s : Simple g
  d : AtMost g 4
  av : Avoidable g

theorem Valid.nf (v : Valid g) : NoFour g := columns v.s v.av

theorem same_three (v : Valid g) (h : Rich g x y) (k : Rich g x z)
    (m : Common g x y a) : Common g x z a := by
  classical
  by_cases eq : y = z
  · exact eq ▸ m
  obtain ⟨U,c,i⟩ := h.set
  obtain ⟨W,d,j⟩ := k.set
  have cap := v.d x (U ∪ W) (fun t p => (mem_union.mp p).elim (fun q => (i t q).1)
    (fun q => (j t q).1))
  have f := card_union_add_card_inter U W
  obtain ⟨r,hr,t,ht,rt⟩ := one_lt_card.mp (show 1 < (U ∩ W).card by omega)
  obtain ⟨r1,r2⟩ := mem_inter.mp hr
  obtain ⟨t1,t2⟩ := mem_inter.mp ht
  by_cases ra : r = a
  · exact ra ▸ j _ r2
  by_cases ta : t = a
  · exact ta ▸ j _ t2
  obtain ⟨b,q,rb,tb⟩ := third k r t
  by_cases ab : a = b
  · exact ab.symm ▸ q
  exact (neg_forces.mpr v.av (overlap v.s h.1 k.1 eq
    (i r r1) (i t t1) m (j r r2) (j t t2) q rt ra rb ta tb ab)).elim

structure Matrix (g : V → V → Prop) (A B : Finset V) : Prop where
  left : A.card = 3
  right : B.card = 3
  full : ∀ x ∈ A, ∀ y ∈ B, g x y

theorem Matrix.flip (v : Valid g) (w : Matrix g A B) : Matrix g B A :=
  ⟨w.right,w.left,fun x h y i => v.s.2 _ _ (w.full y i x h)⟩

theorem Matrix.row (w : Matrix g A B) (i : x ∈ A) (j : y ∈ A) (ne : x ≠ y) :
    Rich g x y := by
  obtain ⟨a,ha,b,hb,c,hc,p,q,r⟩ := two_lt_card.mp (show 2 < B.card by rw [w.right]; decide)
  exact ⟨ne,a,b,c,⟨w.full _ i _ ha,w.full _ j _ ha⟩,⟨w.full _ i _ hb,w.full _ j _ hb⟩,
    ⟨w.full _ i _ hc,w.full _ j _ hc⟩,p,q,r⟩

theorem Matrix.trap (v : Valid g) (w : Matrix g A B) (i : x ∈ A) (k : Rich g x z) :
    z ∈ A := by
  classical
  obtain ⟨y,m,ne⟩ := exists_mem_ne (s := A) (by rw [w.left]; decide) x
  have l (a) (ha : a ∈ B) : g z a :=
    (same_three v (w.row i m ne.symm) k ⟨w.full _ i _ ha,w.full _ m _ ha⟩).2
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < B.card by rw [w.right]; decide)
  by_contra out
  have cap := v.nf ab (insert z A) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|j
    · exact ⟨v.s.2 _ _ (l a ha),v.s.2 _ _ (l b hb)⟩
    exact ⟨v.s.2 _ _ (w.full _ j _ ha),v.s.2 _ _ (w.full _ j _ hb)⟩)
  rw [card_insert_of_not_mem out,w.left] at cap
  omega

theorem Matrix.column (v : Valid g) (w : Matrix g A B) (i : x ∈ A) (j : y ∈ A)
    (ne : x ≠ y) (k : Common g x y a) : a ∈ B := by
  classical
  by_contra out
  have cap := v.nf ne (insert a B) (by
    intro u p
    rcases mem_insert.mp p with rfl|m
    · exact k
    exact ⟨w.full _ i _ m,w.full _ j _ m⟩)
  rw [card_insert_of_not_mem out,w.right] at cap
  omega

variable [DecidableEq V] {R : Edge V → Edge V → Prop} {M : Part V}
  {e f : Edge V}

structure Turn (g : V → V → Prop) (R : Edge V → Edge V → Prop) (x a y b : V) : Prop where
  sq : Quad g x a y b
  rich : Rich g x y
  eq : R {x,a} {y,b}

def Step (g : V → V → Prop) (R : Edge V → Edge V → Prop) (e f : Edge V) :=
  ∃ x a y b, Turn g R x a y b ∧ e = {x,a} ∧ f = {y,b}

theorem reverse (r : Layout g R) (i : Step g R e f) : Step g R f e := by
  obtain ⟨x,a,y,b,t,rfl,rfl⟩ := i
  exact ⟨_,_,_,_,⟨t.sq.rot.rot,t.rich.flip,r.eqv.symm t.eq⟩,rfl,rfl⟩

theorem read (s : Simple g) (i : Step g R {x,a} f) :
    (∃ y b, Turn g R x a y b ∧ f = {y,b}) ∨ (∃ y b, Turn g R a x y b ∧ f = {y,b}) := by
  obtain ⟨u,v,w,t,k,h,rfl⟩ := i
  rcases Quartic.pairs h.symm (sep s k.sq.a) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨_,_,k,rfl⟩
  exact .inr ⟨_,_,k,rfl⟩

theorem Matrix.closed (v : Valid g) (w : Matrix g A B)
    (i : x ∈ A) (j : a ∈ B) (m : Step g R {x,a} f) :
    ∃ y ∈ A, ∃ b ∈ B, f = {y,b} := by
  rcases read v.s m with ⟨y,b,t,rfl⟩|⟨y,b,t,rfl⟩
  · have l := w.trap v i t.rich
    exact ⟨_,l,_,w.column v i l t.rich.1 ⟨v.s.2 _ _ t.sq.d,t.sq.c⟩,rfl⟩
  have l := (w.flip v).trap v j t.rich
  exact ⟨_,(w.flip v).column v j l t.rich.1 ⟨v.s.2 _ _ t.sq.d,t.sq.c⟩,_,l,pair_comm _ _⟩

structure Long (g : V → V → Prop) (R : Edge V → Edge V → Prop) (M : Part V) : Prop where
  valid : Valid g
  lay : Layout g R
  mat : Matching M
  conn : Joined (Step g R) M
  big : 3 < M.card

theorem Long.unique (l : Long g R M) (i : ({x,a} : Edge V) ∈ M) (h : Rich g x y)
    (w : Common g x y a) (k : Rich g x z) : y = z := by
  classical
  by_contra ne
  obtain ⟨U,c,j⟩ := h.set
  let X : Finset V := {x,y,z}
  have t : Matrix g X U := by
    refine ⟨by simp [X,h.1,k.1,ne],c,?_⟩
    intro e m f u
    simp only [X,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact (j f u).1
    · exact (j f u).2
    exact (same_three l.valid h k (j f u)).2
  have x0 : x ∈ X := by simp [X]
  have y0 : y ∈ X := by simp [X]
  have p := t.column l.valid x0 y0 h.1 w
  have hold := l.conn (fun e => ∃ b ∈ X, ∃ d ∈ U, e = {b,d}) ⟨_,i,_,x0,_,p,rfl⟩ (by
    rintro e _ f _ m ⟨b,r,d,o,rfl⟩
    exact t.closed l.valid r o m)
  have sz : M.card ≤ X.card := by
    apply hit_bound l.mat
    intro e m
    obtain ⟨b,r,d,_,rfl⟩ := hold e m
    exact ⟨_,r,by simp⟩
  rw [t.left] at sz
  exact (not_le_of_gt l.big) sz

end Links
end Quartic

