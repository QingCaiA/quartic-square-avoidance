import Quartic.SixStar

namespace Quartic.Six
open Finset B1 Neon Triple
variable {V : Type} {g : V → V → Prop} {p x y z a b : V}

/-- The empty row represents the exceptional vertex. -/
structure Rows (g : V → V → Prop) (p : V) where
  v : Geometry g
  one : ∀ x, Poor g x ↔ x = p
  C : V → Finset V
  empty : C p = ∅
  size : ∀ {x}, x ≠ p → (C x).card = 3
  edge : ∀ {x a}, a ∈ C x → g x a
  mate : ∀ {x}, x ≠ p → ∃ y, x ≠ y ∧ C x = C y
  fill : ∀ {x y a}, Rich g x y → Common g x y a → a ∈ C x

theorem rows (v : Geometry g) (one : ∀ x, Poor g x ↔ x = p) : Nonempty (Rows g p) := by
  classical
  have poles (x) : x ≠ p → ∃ y, Rich g x y :=
    fun n => Classical.byContradiction fun m => n ((one _).mp m)
  have ex (x) : ∃ S : Finset V, (x = p → S = ∅) ∧
      (x ≠ p → S.card = 3 ∧ ∃ y, Rich g x y ∧ ∀ a ∈ S, Common g x y a) := by
    by_cases n : x = p
    · exact ⟨∅,fun _ => rfl,fun k => (k n).elim⟩
    obtain ⟨y,h⟩ := poles _ n
    obtain ⟨S,k,e⟩ := h.set
    exact ⟨S,fun f => (n f).elim,fun _ => ⟨k,y,h,e⟩⟩
  choose C spec using ex
  have np {x y} (i : Rich g x y) : x ≠ p := fun f => (one _).mpr f ⟨_,i⟩
  have sub {x y} (h : Rich g x y) : ∀ a ∈ C x, Common g x y a := by
    obtain ⟨_,t,i⟩ := ((spec x).2 (np h)).2
    exact fun a m => v.localTest.2 t h (i a m)
  have edge {x a} (i : a ∈ C x) : g x a := by
    by_cases n : x = p
    · rw [(spec x).1 n] at i; simp at i
    obtain ⟨_,r⟩ := poles x n
    exact (sub r a i).1
  have fill {x y a} (h : Rich g x y) (i : Common g x y a) : a ∈ C x := by
    apply Classical.byContradiction
    intro outside
    have d := v.localTest.1 h.1 (insert a (C x)) (fun z m =>
      (mem_insert.mp m).elim (fun e => e.symm ▸ i) (sub h z))
    rw [card_insert_of_not_mem outside,((spec x).2 (np h)).1] at d
    omega
  refine ⟨⟨v,one,C,(spec _).1 rfl,fun {_} n => ((spec _).2 n).1,@edge,?_,@fill⟩⟩
  intro x n
  obtain ⟨y,r⟩ := poles _ n
  exact ⟨_,r.1,eq_of_subset_of_card_le (fun a i => fill r.flip (sub r a i).rev)
    ((((spec y).2 (np r.flip)).1).trans ((spec x).2 n).1.symm).le⟩

namespace Rows
variable (r : Rows g p)

theorem np (i : y ∈ r.C x) : x ≠ p := by
  rintro rfl
  rw [r.empty] at i; simp at i

theorem transfer (n : x ≠ p) (e : r.C x = r.C y) : y ≠ p := by
  rintro rfl
  have := r.size n; rw [e,r.empty,card_empty] at this; contradiction

theorem other (i : a ∈ r.C x) : r.C a ≠ r.C x := by
  intro e
  exact r.v.s.1 a (r.edge (e.symm ▸ i : a ∈ r.C a))

theorem richEq (e : Rich g x y) : r.C x = r.C y := by
  obtain ⟨A,w,h⟩ := e.set
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < A.card by omega)
  have u : A = r.C x := eq_of_subset_of_card_le (fun _ m => r.fill e (h _ m))
    ((r.size (r.np (r.fill e (h _ i)))).trans w.symm).le
  exact u.symm.trans (eq_of_subset_of_card_le (fun _ m => r.fill e.flip (h _ m).rev)
    ((r.size (r.np (r.fill e.flip (h _ i).rev))).trans w.symm).le)

theorem eqRich (n : x ≠ p) (d : x ≠ y) (e : r.C x = r.C y) : Rich g x y := by
  obtain ⟨a,i,b,j,c,k,l,m,o⟩ := two_lt_card.mp (show 2 < (r.C x).card by rw [r.size n]; decide)
  have both {a} (i : a ∈ r.C x) : Common g x y a := ⟨r.edge i,r.edge (e ▸ i : a ∈ r.C y)⟩
  exact ⟨d,a,b,c,both i,both j,both k,l,m,o⟩

theorem exactCol (n : x ≠ p) (d : x ≠ y) (e : r.C x = r.C y) (a1 : g x a) (a2 : g y a) :
    a ∈ r.C x := r.fill (r.eqRich n d e) ⟨a1,a2⟩

theorem spare (n : x ≠ p) (h : g x y) (i : y ∉ r.C x)
    (k : g x z) (m : z ∉ r.C x) : y = z := by
  classical
  by_contra ne
  have l := r.v.d x (insert y (insert z (r.C x))) (by
    intro t w
    rcases mem_insert.mp w with rfl|u
    · exact h
    rcases mem_insert.mp u with rfl|u
    · exact k
    exact r.edge u)
  rw [card_insert_of_not_mem (by simp [ne,i]),card_insert_of_not_mem m,r.size n] at l
  omega

theorem reverseCol (i : y ∈ r.C x) (n : y ≠ p) :
    ∃ t ∈ r.C y, r.C t = r.C x := by
  obtain ⟨z,d,e⟩ := r.mate (r.np i)
  by_cases h : x ∈ r.C y
  · exact ⟨x,h,rfl⟩
  exact ⟨z,Classical.byContradiction fun k => d (r.spare n
    (r.v.s.2 _ _ (r.edge i)) h (r.v.s.2 _ _ (r.edge (e ▸ i : y ∈ r.C z))) k),e.symm⟩

def Rep (S : Finset V) (X : Finset V) :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ r.C a = X ∧ r.C b = X

noncomputable def D (x : V) : Finset V := by
  classical
  exact if i : ∃ X, r.Rep (r.C x) X then Classical.choose i else r.C x

def Reg (x : V) := r.D x ≠ r.C x
def Fork (x : V) := x ≠ p ∧ ¬r.Reg x
def Outer (x y : V) := y ∈ r.C x ∧ r.C y ≠ r.D x
def Center (x : V) := ∃ y, r.Outer x y ∧ x ∈ r.C y
def Blank (x y : V) := y ∉ r.C x ∧ x ∉ r.C y

theorem sameD (e : r.C x = r.C y) : r.D x = r.D y := by unfold D; rw [e]

theorem pair (n : r.Reg x) : r.Rep (r.C x) (r.D x) := by
  classical
  unfold Reg D at *
  split
  · exact Classical.choose_spec (by assumption)
  exact (n (by rw [dif_neg (by assumption)])).elim

theorem repeated (i : a ∈ r.C x) (j : b ∈ r.C x) (n : a ≠ b)
    (e : r.C a = r.C b) : r.C a = r.D x := by
  classical
  have has : ∃ X, r.Rep (r.C x) X := ⟨_,a,i,b,j,n,rfl,e.symm⟩
  have ground : r.Rep (r.C x) (r.D x) := by rw [D,dif_pos has]; exact Classical.choose_spec has
  obtain ⟨u,h,v,k,w,s,t⟩ := ground
  by_contra fail
  have au : a ≠ u := fun f => fail (f.symm ▸ s)
  have av : a ≠ v := fun f => fail (f.symm ▸ t)
  have bu : b ≠ u := fun f => fail (e.trans (f.symm ▸ s))
  have bv : b ≠ v := fun f => fail (e.trans (f.symm ▸ t))
  have le := card_le_card (show ({a,b,u,v} : Finset V) ⊆ r.C x from
    insert_subset i (insert_subset j (insert_subset h (singleton_subset_iff.mpr k))))
  rw [r.size (r.np i),card_insert_of_not_mem (by simp [n,au,av]),
      card_eq_three.mpr ⟨_,_,_,bu,bv,w,rfl⟩] at le
  omega

theorem regOf (i : a ∈ r.C x) (e : r.C a = r.D x) : r.Reg x :=
  fun m => r.other i (e.trans m)

theorem regSame (n : r.Reg x) (e : r.C x = r.C y) : r.Reg y :=
  fun m => n ((r.sameD e).trans (m.trans e.symm))

theorem regLive (n : r.Reg x) : x ≠ p := by
  obtain ⟨_,i,_⟩ := r.pair n; exact r.np i

theorem notPairP (d : x ≠ y) (e : r.C x = r.C y) : x ≠ p := by
  rintro rfl
  exact r.transfer d.symm e.symm rfl

theorem opp (n : r.Reg x) (e : r.C y = r.D x) :
    x ∈ r.C y ∧ y ∈ r.C x ∧ r.D y = r.C x := by
  obtain ⟨a,i,b,j,l,t,o⟩ := r.pair n
  obtain ⟨z,d,m⟩ := r.mate (r.np i)
  have pull {w} (k : w ∈ r.C a) : w ∈ r.C y := by rw [e,← t]; exact k
  have cp := r.notPairP l (t.trans o.symm)
  have h := pull (r.exactCol cp l (t.trans o.symm) (r.v.s.2 _ _ (r.edge i))
    (r.v.s.2 _ _ (r.edge j)))
  have k := pull (r.exactCol cp l (t.trans o.symm)
    (r.v.s.2 _ _ (r.edge (m ▸ i : a ∈ r.C z))) (r.v.s.2 _ _ (r.edge (m ▸ j : b ∈ r.C z))))
  exact ⟨h,r.exactCol (r.np i) d m (r.v.s.2 _ _ (r.edge h)) (r.v.s.2 _ _ (r.edge k)),
    (r.repeated h k d m).symm⟩

theorem opposite (i : y ∈ r.C x) (e : r.C y = r.D x) :
    x ∈ r.C y ∧ r.D y = r.C x := ⟨(r.opp (r.regOf i e) e).1,(r.opp (r.regOf i e) e).2.2⟩

theorem pOuter (i : p ∈ r.C x) : r.Outer x p := by
  refine ⟨i,fun e => ?_⟩
  exact r.np (r.opposite i e).1 rfl

theorem outer_change (i : r.Outer x y) (e : r.C x = r.C z) : r.Outer z y :=
  ⟨e ▸ i.1,(r.sameD e) ▸ i.2⟩

theorem turn (i : r.Outer x y) (n : y ≠ p) : ∃ t, r.Outer y t ∧ r.C t = r.C x := by
  obtain ⟨t,j,e⟩ := r.reverseCol i.1 n
  exact ⟨t,⟨j,fun m => i.2 ((r.opposite j m).2.symm.trans (r.sameD e))⟩,e⟩

theorem receives (i : r.Outer x y) (n : y ≠ p) : r.Center y := by
  obtain ⟨t,j,e⟩ := r.turn i n
  exact ⟨_,j,e.symm ▸ i.1⟩

theorem outer_unique (h : r.Reg x) (i : r.Outer x y) (j : r.Outer x z) : y = z := by
  classical
  obtain ⟨a,k,b,l,d,t,o⟩ := r.pair h
  have ya : y ≠ a := fun e => i.2 (e.symm ▸ t)
  have yb : y ≠ b := fun e => i.2 (e.symm ▸ o)
  have za : z ≠ a := fun e => j.2 (e.symm ▸ t)
  have zb : z ≠ b := fun e => j.2 (e.symm ▸ o)
  by_contra ne
  have le := card_le_card (show ({y,z,a,b} : Finset V) ⊆ r.C x from
    insert_subset i.1 (insert_subset j.1 (insert_subset k (singleton_subset_iff.mpr l))))
  rw [r.size (r.np k),card_insert_of_not_mem (by simp [ne,ya,yb]),card_eq_three.mpr ⟨_,_,_,za,zb,d,rfl⟩] at le
  omega

end Rows
end Quartic.Six

