import Quartic.NeonExact
import Quartic.PoleCycles
namespace Quartic.Neon
open Finset Triple B1

variable {V C : Type} {g : V → V → Prop} {p x y z : V}

/-- Isolate p. All surviving vertices have exactly their neighbours in G-p. -/
def cut (g : V → V → Prop) (p x y : V) := x ≠ p ∧ y ≠ p ∧ g x y

def Drops (g : V → V → Prop) (p x : V) :=
  (∃ y, Rich g x y) ∧ Poor (cut g p) x

theorem dropTest : Drops g p x ↔ (∃ y, Rich g x y) ∧ Poor (cut g p) x := Iff.rfl

theorem forget (r : Rich (cut g p) x y) : Rich g x y := by
  obtain ⟨d,a,b,c,i,j,k,u,v,w⟩ := r
  exact ⟨d,a,b,c,⟨i.1.2.2,i.2.2.2⟩,⟨j.1.2.2,j.2.2.2⟩,⟨k.1.2.2,k.2.2.2⟩,u,v,w⟩

theorem loss_iff (h : Aligned g) (q : Poor g p) (r : Rich g x y) :
    Drops g p x ↔ Common g x y p := by
  constructor
  · intro k
    by_contra no
    have xp : x ≠ p := fun f => q ⟨y,f ▸ r⟩
    have yp : y ≠ p := fun f => q ⟨x,f ▸ r.flip⟩
    have ok {u} (m : Common g x y u) : Common (cut g p) x y u := by
      have up : u ≠ p := fun f => no (f ▸ m)
      exact ⟨⟨xp,up,m.1⟩,⟨yp,up,m.2⟩⟩
    obtain ⟨d,a,b,c,i,j,l,u,v,w⟩ := r
    exact k.2 ⟨y,d,a,b,c,ok i,ok j,ok l,u,v,w⟩
  intro i
  refine ⟨⟨y,r⟩,?_⟩
  rintro ⟨z,k⟩
  have j := h.2 r (forget k) i
  obtain ⟨d,a,b,c,l,m,n,u,v,w⟩ := k
  have t {z'} (f : Common (cut g p) x z z') : Common g x z z' :=
    ⟨f.1.2.2,f.2.2.2⟩
  rcases fourth (h.1 d) (t l) (t m) (t n) j u v w with e|e|e
  · exact l.1.2.1 e.symm
  · exact m.1.2.1 e.symm
  exact n.1.2.1 e.symm

theorem uniqueMate (s : Simple g) (h : Aligned g) (q : Poor g p) (k : Drops g p x)
    (r : Rich g x y) (t : Rich g x z) : y = z := by
  classical
  by_contra n
  have i := (loss_iff h q r).mp k
  have j := (loss_iff h q t).mp k
  obtain ⟨a,u,ne,_⟩ := third r p p
  have v := h.2 r t u
  exact q ⟨a,ne,x,y,z,⟨s.2 _ _ i.1,s.2 _ _ u.1⟩,⟨s.2 _ _ i.2,s.2 _ _ u.2⟩,
    ⟨s.2 _ _ j.2,s.2 _ _ v.2⟩,r.1,t.1,n⟩

theorem partner (h : Aligned g) (q : Poor g p) (k : Drops g p x) :
    ∃ y, Drops g p y ∧ Rich g x y := by
  obtain ⟨y,r⟩ := k.1
  exact ⟨y,(loss_iff h q r.flip).mpr ((loss_iff h q r).mp k).rev,r⟩

/-- No assumption about the other poor vertices or about avoidability. -/
theorem trichotomy (s : Simple g) (d : AtMost g 4) (h : Aligned g) (q : Poor g p)
    (S : Finset V) (a : ∀ x, x ∈ S ↔ Drops g p x) :
    S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
  classical
  have cap := d p S (by
    intro x i
    obtain ⟨y,r⟩ := ((a x).mp i).1
    exact s.2 _ _ ((loss_iff h q r).mp ((a x).mp i)).1)
  by_cases b : S.Nonempty
  · obtain ⟨x,i⟩ := b
    obtain ⟨y,k,r⟩ := partner h q ((a x).mp i)
    have j := (a y).mpr k
    have lo := card_le_card (show ({x,y} : Finset V) ⊆ S from
      insert_subset i (singleton_subset_iff.mpr j))
    rw [card_pair r.1] at lo
    by_cases sub : S ⊆ {x,y}
    · have up := (card_le_card sub).trans card_le_two
      omega
    obtain ⟨z,l,out⟩ := not_subset.mp sub
    simp only [mem_insert,mem_singleton,not_or] at out
    obtain ⟨w,m,t⟩ := partner h q ((a z).mp l)
    have wx : w ≠ x := by
      intro e
      subst w
      exact out.2 (uniqueMate s h q ((a x).mp i) t.flip r)
    have wy : w ≠ y := by
      intro e
      subst w
      exact out.1 (uniqueMate s h q k t.flip r.flip)
    have four := card_le_card (show ({w,z,x,y} : Finset V) ⊆ S from
      insert_subset ((a w).mpr m) (insert_subset l (insert_subset i (singleton_subset_iff.mpr j))))
    rw [card_insert_of_not_mem (by simp [wx,wy,t.1.symm]),
      card_eq_three.mpr ⟨_,_,_,out.1,out.2,r.1,rfl⟩] at four
    omega
  exact .inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b))

/-- A fixed old colouring on a surviving rectangle forces both new labels.
In particular a bichromatic rectangle, or either occupied label, rules out extension. -/
theorem forced {u v : V} {c : V → V → C} (s : Simple g) (h : Proper g c) (t : Safe g c)
    (uv : u ≠ v) (i : Common g u v x) (j : Common g u v y) (k : Common g u v p)
    (xp : x ≠ p) (yp : y ≠ p) (e : c u x = c v y) :
    c u p = c v x ∧ c v p = c u y ∧ c v x ≠ c u y ∧
      (∀ z, g u z → z ≠ p → c u z ≠ c v x) ∧
      (∀ z, g v z → z ≠ p → c v z ≠ c u y) := by
  have pair {w} (m : Common g u v w) (n : w ≠ p) :
      c u w = c v p ∨ c v w = c u p := by
    have r := m.square k s uv n
    exact (t r.a r.b r.c r.d r.e r.f).imp_right
      fun l => (h.sym m.2).trans (l.trans (h.sym r.d))
  have f := (pair i xp).resolve_left (fun a => yp (h.inj j.2 k.2 (e.symm.trans a)))
  have l := (pair j yp).resolve_right (fun a => xp (h.inj i.1 k.1 (e.trans a)))
  refine ⟨f.symm,l.symm,?_,fun z a n r => n (h.inj a k.1 (r.trans f)),
    fun z a n r => n (h.inj a k.2 (r.trans l))⟩
  intro a
  exact uv (h.inj (s.2 _ _ k.1) (s.2 _ _ k.2)
    ((h.sym k.1).symm.trans (f.symm.trans (a.trans (l.trans (h.sym k.2))))))

end Quartic.Neon
