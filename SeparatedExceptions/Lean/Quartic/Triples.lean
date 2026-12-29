import Quartic.Joint

namespace Quartic
open Finset
namespace Triple
variable {V : Type} {g : V → V → Prop} {x y z a b c u v : V}

def Rich (g : V → V → Prop) (x y : V) :=
  x ≠ y ∧ ∃ a b c, Common g x y a ∧ Common g x y b ∧ Common g x y c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c

def Covered (g : V → V → Prop) :=
  ∀ ⦃x a y b⦄, Quad g x a y b → Rich g x y ∨ Rich g a b

def UniqueSide (g : V → V → Prop) :=
  ∀ ⦃x a y b⦄, Quad g x a y b → Rich g x y → ¬Rich g a b

theorem Rich.flip (h : Rich g x y) : Rich g y x := by
  obtain ⟨d,a,b,c,i,j,k,p,q,r⟩ := h
  exact ⟨d.symm,a,b,c,i.rev,j.rev,k.rev,p,q,r⟩

theorem Rich.set (h : Rich g x y) :
    ∃ A : Finset V, A.card = 3 ∧ ∀ a ∈ A, Common g x y a := by
  classical
  obtain ⟨_,a,b,c,i,j,k,p,q,r⟩ := h
  refine ⟨{a,b,c},by simp [p,q,r],?_⟩
  intro t m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> assumption

theorem polar_unique (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (h : Rich g x y) (k : Rich g x z) : y = z := by
  classical
  by_contra ne
  obtain ⟨A,ca,i⟩ := h.set
  obtain ⟨B,cb,j⟩ := k.set
  have w := d x (A ∪ B) (fun t m => (mem_union.mp m).elim (fun p => (i t p).1)
    (fun p => (j t p).1))
  have f := card_union_add_card_inter A B
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (A ∩ B).card by omega)
  obtain ⟨a1,a2⟩ := mem_inter.mp ha
  obtain ⟨b1,b2⟩ := mem_inter.mp hb
  exact u ((i _ a1).square (i _ b1) s h.1 ab) h
    ⟨ab,x,y,z,⟨s.2 _ _ (i _ a1).1,s.2 _ _ (i _ b1).1⟩,
      ⟨s.2 _ _ (i _ a1).2,s.2 _ _ (i _ b1).2⟩,
      ⟨s.2 _ _ (j _ a2).2,s.2 _ _ (j _ b2).2⟩,h.1,k.1,ne⟩

def Port (g : V → V → Prop) (x a : V) := ∃ z, Rich g a z ∧ g x z

theorem outside (s : Simple g) (u : UniqueSide g) (h : Rich g x y)
    (a1 : Common g x y a) (k : Rich g a z) (p : g x z) : ¬g y z :=
  fun yz => u (a1.square (show Common g x y z from ⟨p,yz⟩) s h.1 k.1) h k

theorem one_port (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (h : Rich g x y) (i : Common g x y a) (j : Common g x y b)
    (p : Port g x a) (q : Port g x b) : a = b := by
  classical
  obtain ⟨v,k,xv⟩ := p
  obtain ⟨w,l,xw⟩ := q
  have yv := outside s u h i k xv
  have yw := outside s u h j l xw
  have e : v = w := by
    by_contra ne
    obtain ⟨A,m,t⟩ := h.set
    have ov : v ∉ A := fun hv => yv (t v hv).2
    have ow : w ∉ A := fun hw => yw (t w hw).2
    have sz := d x (insert v (insert w A)) (by
      intro z r
      rw [mem_insert,mem_insert] at r
      rcases r with rfl|rfl|r
      · exact xv
      · exact xw
      exact (t z r).1)
    rw [card_insert_of_not_mem (by simp [ne,ov]),card_insert_of_not_mem ow,m] at sz
    omega
  subst w
  exact polar_unique s d u k.flip l.flip

structure Rotor (g : V → V → Prop) (x y : V) (D : V → V → Prop) : Prop where
  xor : ∀ ⦃a b⦄, Common g x y a → Common g x y b → a ≠ b → (D a b ↔ ¬D b a)
  uniq : ∀ ⦃a b c⦄, D a b → D a c → b = c
  back : ∀ ⦃a b c⦄, D b a → D c a → b = c
  stop : ∀ ⦃a b⦄, Common g x y a → Common g x y b → D a b → Port g x a → ¬Port g y b

def ring (a b c u v : V) := (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)

theorem local_rotor (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (nf : NoFour g) (h : Rich g x y) : ∃ D, Rotor g x y D := by
  obtain ⟨ne,a,b,c,i,j,k,p,q,r⟩ := h
  have H : Rich g x y := ⟨ne,a,b,c,i,j,k,p,q,r⟩
  let D := ring a b c
  have cov {w} (m : Common g x y w) := fourth (nf ne) i j k m p q r
  have flip {v w} (m : Common g x y v) (n : Common g x y w) (e : v ≠ w) :
      D v w ↔ ¬D w v := by
    unfold D ring
    have w1 := cov m
    have w2 := cov n
    rcases w1 with h1|h1|h1 <;> rcases w2 with h2|h2|h2 <;> rw [h1,h2] at e ⊢ <;>
      first | exact (e rfl).elim | simp [p,q,r,Ne.symm p,Ne.symm q,Ne.symm r]
  have uniq : ∀ ⦃l v w⦄, D l v → D l w → v = w := by
    unfold D ring
    rintro l v w (⟨e,f⟩|⟨e,f⟩|⟨e,f⟩) (⟨t,m⟩|⟨t,m⟩|⟨t,m⟩) <;>
      first | exact f.trans m.symm | exact absurd (e.symm.trans t) p |
         exact absurd (e.symm.trans t) q | exact absurd (e.symm.trans t) r |
         exact absurd (t.symm.trans e) p | exact absurd (t.symm.trans e) q | exact absurd (t.symm.trans e) r
  have back : ∀ ⦃l v w⦄, D v l → D w l → v = w := by
    unfold D ring
    rintro l v w (⟨f,e⟩|⟨f,e⟩|⟨f,e⟩) (⟨m,t⟩|⟨m,t⟩|⟨m,t⟩) <;>
      first | exact f.trans m.symm | exact absurd (e.symm.trans t) p |
         exact absurd (e.symm.trans t) q | exact absurd (e.symm.trans t) r |
         exact absurd (t.symm.trans e) p | exact absurd (t.symm.trans e) q | exact absurd (t.symm.trans e) r
  by_cases fail : ∃ v w, Common g x y v ∧ Common g x y w ∧ D v w ∧ Port g x v ∧ Port g y w
  · obtain ⟨v,w,m,n,l,av,aw⟩ := fail
    refine ⟨fun e f => D f e,⟨fun _ _ i j e => flip j i e.symm,back,uniq,?_⟩⟩
    intro v' w' i' j' l' bv bw
    have ev := one_port s d u H i' m bv av
    have ew := one_port s d u H.flip j'.rev n.rev bw aw
    subst v' w'
    have vn : v ≠ w := by
      rcases l with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> first | assumption | exact q.symm
    exact (flip m n vn).mp l l'
  exact ⟨D,⟨fun _ _ i j e => flip i j e,uniq,back,
    fun v w m n k av aw => fail ⟨v,w,m,n,k,av,aw⟩⟩⟩

end Triple
end Quartic

