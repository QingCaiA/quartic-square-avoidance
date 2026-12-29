import Quartic.SixPins
namespace Quartic.Six
open Finset

theorem doubleCount {A : Type} (S : Finset A) (J : A → A → Prop)
    (sym : ∀ ⦃x y⦄, J x y → J y x)
    (ne : ∀ ⦃x y⦄, J x y → x ≠ y)
    (uniq : ∀ ⦃x y z⦄, J x y → J x z → y = z)
    (all : ∀ x ∈ S, ∃ y ∈ S, J x y) : ∃ k, S.card = k + k := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,i⟩ := h
      obtain ⟨y,j,m⟩ := all x i
      have k : y ∈ S.erase x := mem_erase.mpr ⟨(ne m).symm,j⟩
      obtain ⟨n,d⟩ := ih ((S.erase x).erase y)
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset i)) (by
          intro a l
          obtain ⟨ay,l'⟩ := mem_erase.mp l
          obtain ⟨ax,l''⟩ := mem_erase.mp l'
          obtain ⟨b,w,f⟩ := all a l''
          have by' : b ≠ y := by rintro rfl; exact ax (uniq (sym f) (sym m))
          have bx : b ≠ x := by rintro rfl; exact ay (uniq (sym f) m)
          exact ⟨b,mem_erase.mpr ⟨by',mem_erase.mpr ⟨bx,w⟩⟩,f⟩)
      have := card_erase_add_one i
      have := card_erase_add_one k
      exact ⟨n+1,by omega⟩
    rw [not_nonempty_iff_eq_empty.mp h]; exact ⟨0,rfl⟩

namespace Rows
open B1 Neon Triple
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} (r : Six.Rows g p)

theorem outer_two (h : r.Reg x) (l : r.Outer x y) :
    ∃ a ∈ r.C x, ∃ b ∈ r.C x, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ r.C a = r.D x ∧ r.C b = r.D x := by
  obtain ⟨a,i,b,j,n,t,k⟩ := r.pair h
  exact ⟨_,i,_,j,n,fun e => l.2 (e ▸ t),fun e => l.2 (e ▸ k),t,k⟩

theorem extOpp (h : r.Reg x) (l : r.Outer x y) (e : r.C a = r.D x) :
    ∃ b, r.Outer a b := by
  by_contra fail
  have ap := r.opp h e
  have ar := r.regOf ap.1 ap.2.2.symm
  have same {z} (k : z ∈ r.C a) : r.C z = r.C x :=
    (Classical.byContradiction (p := r.C z = r.D a) fun m => fail ⟨z,k,m⟩).trans ap.2.2
  have both {z} (k : z ∈ r.C a) : Common g a y z :=
    ⟨r.edge k,r.v.s.2 _ _ (r.edge (show y ∈ r.C z by rw [same k]; exact l.1))⟩
  obtain ⟨u,i,v,j,w,k,n,m,o⟩ := two_lt_card.mp (show 2 < (r.C a).card by
    rw [r.size (r.regLive ar)]; decide)
  exact l.2 ((r.richEq (show Rich g a y from
    ⟨fun t => l.2 (t ▸ e),u,v,w,both i,both j,both k,n,m,o⟩)).symm.trans e)

theorem side (n : r.Reg x) : ∃ a, r.C a = r.D x := by
  obtain ⟨a,_,_,_,_,i,_⟩ := r.pair n; exact ⟨a,i⟩

theorem outerPin (i : r.Outer x a) (n : a ≠ p) : ∃ y, r.C y = r.C x ∧ r.Pin y a := by
  obtain ⟨y,j,e⟩ := r.turn i n
  exact ⟨y,e,⟨r.outer_change i e.symm,j.1⟩⟩

theorem forkSame (j : r.Fork x) (e : r.C x = r.C y) : r.Fork y :=
  ⟨r.transfer j.1 e,fun n => j.2 (r.regSame n e.symm)⟩

def End (x : V) := r.Reg x ∧ p ∈ r.C x

theorem anotherEnd [Fintype V] (ex : r.End x) :
    ∃ y, r.End y ∧ r.C x ≠ r.C y := by
  classical
  let S := univ.filter r.Center
  let F := univ.filter r.Fork
  let L := S \ F
  let B := univ.filter fun x => r.Reg x ∧ ∃ z, r.Outer x z
  let T := B.image r.C
  have mc {i} : i ∈ S ↔ r.Center i := by simp [S]
  have mf {i} : i ∈ F ↔ r.Fork i := by simp [F]
  have ts {a} : r.C a ∈ T ↔ r.Reg a ∧ ∃ z, r.Outer a z := by
    constructor
    · intro i
      obtain ⟨b,k,e⟩ := mem_image.mp i
      obtain ⟨j,z,l⟩ := (mem_filter.mp k).2
      exact ⟨r.regSame j e,_,r.outer_change l e⟩
    exact fun k => mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,k⟩,rfl⟩
  obtain ⟨i,evenS⟩ := doubleCount S r.Pin (fun {_ _} t => t.flip)
    (fun {_ _} t => sep r.v.s (r.edge t.1.1)) (fun {_ _ _} => r.pinUnique) (by
      intro a k
      obtain ⟨y,m,n⟩ := mc.mp k
      exact ⟨y,mc.mpr (show r.Pin a y from ⟨m,n⟩).flip.center,m,n⟩)
  let mates (a b : V) := r.Fork a ∧ r.Fork b ∧ a ≠ b ∧ r.C a = r.C b
  obtain ⟨j,evenF⟩ := doubleCount F mates
    (fun {_ _} t => ⟨t.2.1,t.1,t.2.2.1.symm,t.2.2.2.symm⟩)
    (fun {_ _} t => t.2.2.1)
    (fun {_ _ _} t w => r.thin (r.forkDrop t.1) t.2.2.1 t.2.2.2 w.2.2.1 w.2.2.2) (by
      intro a k
      have f := mf.mp k
      obtain ⟨b,d,e⟩ := r.mate f.1
      exact ⟨_,mf.mpr (r.forkSame f e),f,r.forkSame f e,d,e⟩)
  let opps (C D : Finset V) := ∃ a, r.Reg a ∧ r.C a = C ∧ r.D a = D
  obtain ⟨k,evenT⟩ := doubleCount T opps (by
    rintro _ _ ⟨a,n,rfl,rfl⟩
    obtain ⟨b,e⟩ := r.side n
    have t := r.opp n e
    exact ⟨b,r.regOf t.1 t.2.2.symm,e,t.2.2⟩)
    (by rintro _ _ ⟨_,n,rfl,rfl⟩; exact Ne.symm n)
    (by rintro _ _ _ ⟨a,_,rfl,rfl⟩ ⟨b,_,e,rfl⟩; exact (r.sameD e).symm) (by
      intro C m
      obtain ⟨a,l,rfl⟩ := mem_image.mp m
      obtain ⟨n,y,o⟩ := (mem_filter.mp l).2
      obtain ⟨b,e⟩ := r.side n
      have t := r.opp n e
      exact ⟨_,ts.mpr ⟨r.regOf t.1 t.2.2.symm,r.extOpp n o e⟩,a,n,rfl,e.symm⟩)
  have sub : F ⊆ S := fun _ l => mc.mpr (r.forkCenter (mf.mp l))
  have reg {a} (l : a ∈ L) : r.Reg a := by
    obtain ⟨t,u⟩ := mem_sdiff.mp l
    obtain ⟨_,o,_⟩ := mc.mp t
    exact Classical.byContradiction fun m => u (mf.mpr ⟨r.np o.1,m⟩)
  have count : (L.image r.C).card = L.card :=
    card_image_iff.mpr fun _ l _ m e => r.regUnique (reg l) e
      (mc.mp (mem_sdiff.mp l).1) (mc.mp (mem_sdiff.mp m).1)
  have out : r.C x ∉ L.image r.C := by
    intro l
    obtain ⟨a,k,e⟩ := mem_image.mp l
    exact r.terminal (reg k) (e.symm ▸ ex.2) (mc.mp (mem_sdiff.mp k).1)
  by_contra fail
  have eq : T = insert (r.C x) (L.image r.C) := by
    ext C
    constructor
    · intro l
      obtain ⟨a,t,rfl⟩ := mem_image.mp l
      obtain ⟨n,y,o⟩ := (mem_filter.mp t).2
      by_cases w : y = p
      · exact mem_insert.mpr (.inl (Classical.byContradiction
          fun f => fail ⟨a,⟨n,w ▸ o.1⟩,Ne.symm f⟩))
      obtain ⟨z,e,j⟩ := r.outerPin o w
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨z,mem_sdiff.mpr
        ⟨mc.mpr j.center,fun a => (mf.mp a).2 (r.regSame n e.symm)⟩,e⟩))
    intro l
    rcases mem_insert.mp l with rfl|k
    · exact ts.mpr ⟨ex.1,_,r.pOuter ex.2⟩
    obtain ⟨a,t,rfl⟩ := mem_image.mp k
    obtain ⟨b,o,_⟩ := mc.mp (mem_sdiff.mp t).1
    exact ts.mpr ⟨reg t,b,o⟩
  have c : L.card = S.card - F.card := card_sdiff sub
  rw [eq,card_insert_of_not_mem out,count] at evenT
  omega

end Rows
end Quartic.Six

