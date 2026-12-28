import Quartic.Twin

namespace Quartic.B1
open Finset Triple Links
variable {V : Type} {g : V → V → Prop} {x y z a b c : V}

/-- Every vertex is a pole of some copy of K₂,₃. -/
def AllPoles (g : V → V → Prop) : Prop := ∀ x, ∃ y, Rich g x y

/-- The two local conditions on the triples, with no colouring in the input. -/
def Aligned (g : V → V → Prop) : Prop :=
  NoFour g ∧ ∀ ⦃x y z a⦄, Rich g x y → Rich g x z → Common g x y a → Common g x z a

structure Geometry (g : V → V → Prop) : Prop where
  s : Simple g
  d : AtMost g 4
  localTest : Aligned g

theorem aligns (v : Valid g) : Aligned g :=
  ⟨v.nf,fun {_ _ _ _} => same_three v⟩

structure Rows (g : V → V → Prop) where
  v : Geometry g
  C : V → Finset V
  size : ∀ x, (C x).card = 3
  edge : ∀ {x a}, a ∈ C x → g x a
  mate : ∀ x, ∃ y, x ≠ y ∧ C x = C y
  fill : ∀ {x y a}, Rich g x y → Common g x y a → a ∈ C x
  exactCol : ∀ {x y a}, x ≠ y → C x = C y → g x a → g y a → a ∈ C x

theorem rows (v : Geometry g) (p : AllPoles g) : Nonempty (Rows g) := by
  classical
  choose f h using p
  choose C sz sub using fun x => (h x).set
  have fill {x y a} (r : Rich g x y) (i : Common g x y a) : a ∈ C x := by
    by_contra n
    have m := v.localTest.1 r.1 (insert a (C x)) (by
      intro t k
      rcases mem_insert.mp k with rfl|j
      · exact i
      exact v.localTest.2 (h x) r (sub x _ j))
    rw [card_insert_of_not_mem n,sz] at m
    omega
  have eq {x y} (r : Rich g x y) : C x = C y := by
    apply eq_of_subset_of_card_le _ ((sz y).trans (sz x).symm).le
    exact fun _ j => fill r.flip (v.localTest.2 (h x) r (sub x _ j)).rev
  refine ⟨⟨v,C,sz,fun {_ _} i => (sub _ _ i).1,fun x => ⟨_,(h x).1,eq (h x)⟩,@fill,?_⟩⟩
  intro x y a ne e m n
  obtain ⟨b,bh,d,dh,t,th,bd,bt,dt⟩ := two_lt_card.mp (show 2 < (C x).card by rw [sz]; decide)
  have k {u} (i : u ∈ C x) : Common g x y u :=
    ⟨(sub _ _ i).1,(sub y _ (e ▸ i)).1⟩
  exact fill ⟨ne,b,d,t,k bh,k dh,k th,bd,bt,dt⟩ ⟨m,n⟩

theorem Rows.spare (r : Rows g) (h : g x y) (n : y ∉ r.C x)
    (k : g x z) (m : z ∉ r.C x) : y = z := by
  classical
  by_contra ne
  have l := r.v.d x (insert y (insert z (r.C x))) (by
    intro t i
    rcases mem_insert.mp i with rfl|i
    · exact h
    rcases mem_insert.mp i with rfl|i
    · exact k
    exact r.edge i)
  rw [card_insert_of_not_mem (by simp [ne,n]),card_insert_of_not_mem m,r.size] at l
  omega

theorem Rows.other (r : Rows g) (i : a ∈ r.C x) : r.C a ≠ r.C x := by
  intro e
  exact r.v.s.1 a (r.edge (e.symm ▸ i : a ∈ r.C a))

theorem Rows.reverseCol (r : Rows g) (i : y ∈ r.C x) :
    ∃ t ∈ r.C y, r.C t = r.C x := by
  obtain ⟨z,n,e⟩ := r.mate x
  have p := r.v.s.2 _ _ (r.edge i)
  have q := r.v.s.2 _ _ (r.edge (e ▸ i : y ∈ r.C z))
  by_cases h : x ∈ r.C y
  · exact ⟨x,h,rfl⟩
  exact ⟨z,Classical.byContradiction fun k => n (r.spare p h q k),e.symm⟩

theorem Rows.duplicate (r : Rows g) (x : V) :
    ∃ a ∈ r.C x, ∃ b ∈ r.C x, a ≠ b ∧ r.C a = r.C b := by
  classical
  obtain ⟨y,d,e⟩ := r.mate x
  by_contra fail
  have distinct {u t} (i : u ∈ r.C x) (j : t ∈ r.C x) (m : r.C u = r.C t) :
      u = t := Classical.byContradiction fun n => fail ⟨_,i,_,j,n,m⟩
  choose f k using r.mate
  have out {u} (i : u ∈ r.C x) : f u ∉ r.C x :=
    fun j => (k u).1 (distinct i j (k u).2)
  have side {u} (i : u ∈ r.C x) : g x (f u) ∨ g y (f u) := by
    have one : x ∈ r.C u ∨ y ∈ r.C u := by
      by_cases l : x ∈ r.C u
      · exact .inl l
      exact .inr (Classical.byContradiction fun w => d (r.spare
        (r.v.s.2 _ _ (r.edge i)) l (r.v.s.2 _ _ (r.edge (e ▸ i : u ∈ r.C y))) w))
    rw [(k u).2] at one
    exact one.imp (fun l => r.v.s.2 _ _ (r.edge l)) (fun l => r.v.s.2 _ _ (r.edge l))
  have inj {u t} (i : u ∈ r.C x) (j : t ∈ r.C x) (m : f u = f t) : u = t :=
    distinct i j ((k u).2.trans ((congrArg r.C m).trans (k t).2.symm))
  have L {u t} (i : u ∈ r.C x) (j : t ∈ r.C x) (ne : u ≠ t)
      (p : g x (f u)) (q : g x (f t)) : False := ne (inj i j (r.spare p (out i) q (out j)))
  have R {u t} (i : u ∈ r.C x) (j : t ∈ r.C x) (ne : u ≠ t)
      (p : g y (f u)) (q : g y (f t)) : False :=
    ne (inj i j (r.spare p (e ▸ out i) q (e ▸ out j)))
  obtain ⟨a,i,b,j,c,l,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (r.C x).card by
    rw [r.size]; decide)
  rcases side i with s|s <;> rcases side j with t|t <;> rcases side l with u|u <;>
    first | exact L i j ab s t | exact L i l ac s u | exact L j l bc t u |
      exact R i j ab s t | exact R i l ac s u | exact R j l bc t u

structure Blocks (g : V → V → Prop) extends Rows g where
  D : V → Finset V
  pair : ∀ x, ∃ a ∈ C x, ∃ b ∈ C x, a ≠ b ∧ C a = D x ∧ C b = D x

theorem blocks (v : Geometry g) (p : AllPoles g) : Nonempty (Blocks g) := by
  obtain ⟨r⟩ := rows v p
  choose a i b j ne eq using r.duplicate
  exact ⟨r,fun x => r.C (a x),fun x => ⟨_,i x,_,j x,ne x,rfl,(eq x).symm⟩⟩

end Quartic.B1
