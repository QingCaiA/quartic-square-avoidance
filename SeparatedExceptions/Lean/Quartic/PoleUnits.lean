import Quartic.PoleRows

namespace Quartic.B1
open Finset
variable {V : Type} {g : V → V → Prop} {x y z a b c : V}

abbrev UnitId (V : Type) := Finset (Finset V)

namespace Blocks

variable (r : Blocks g)

def Outer (x y : V) := y ∈ r.C x ∧ r.C y ≠ r.D x
def Center (x : V) := ∃ y, r.Outer x y ∧ x ∈ r.C y
def Blank (x y : V) := y ∉ r.C x ∧ x ∉ r.C y

theorem repeated (i : a ∈ r.C x) (j : b ∈ r.C x) (n : a ≠ b)
    (e : r.C a = r.C b) : r.C a = r.D x := by
  classical
  obtain ⟨u,h,v,k,w,s,t⟩ := r.pair x
  by_contra fail
  have au : a ≠ u := fun f => fail (f.symm ▸ s)
  have av : a ≠ v := fun f => fail (f.symm ▸ t)
  have bu : b ≠ u := fun f => fail (e.trans (f.symm ▸ s))
  have bv : b ≠ v := fun f => fail (e.trans (f.symm ▸ t))
  have le := card_le_card (show ({a,b,u,v} : Finset V) ⊆ r.C x from
    insert_subset i (insert_subset j (insert_subset h (singleton_subset_iff.mpr k))))
  rw [r.size,card_insert_of_not_mem (by simp [n,au,av]),card_eq_three.mpr ⟨_,_,_,bu,bv,w,rfl⟩] at le
  omega

theorem sameD (h : r.C x = r.C y) : r.D x = r.D y := by
  obtain ⟨a,i,b,j,n,t,l⟩ := r.pair x
  exact t.symm.trans (r.repeated (h ▸ i) (h ▸ j) n (t.trans l.symm))

theorem opposite (e : r.C y = r.D x) : x ∈ r.C y ∧ y ∈ r.C x ∧ r.D y = r.C x := by
  obtain ⟨a,i,b,j,n,t,l⟩ := r.pair x
  obtain ⟨z,d,m⟩ := r.mate x
  have pull {w} (k : w ∈ r.C a) : w ∈ r.C y := by rw [e,← t]; exact k
  have h := pull (r.exactCol n (t.trans l.symm) (r.v.s.2 _ _ (r.edge i))
    (r.v.s.2 _ _ (r.edge j)))
  have k := pull (r.exactCol n (t.trans l.symm)
    (r.v.s.2 _ _ (r.edge (m ▸ i : a ∈ r.C z))) (r.v.s.2 _ _ (r.edge (m ▸ j : b ∈ r.C z))))
  exact ⟨h,r.exactCol d m (r.v.s.2 _ _ (r.edge h)) (r.v.s.2 _ _ (r.edge k)),
    (r.repeated h k d m).symm⟩

theorem opMem (e : r.C y = r.D x) : x ∈ r.D x := e ▸ (r.opposite e).1

theorem home (x : V) : x ∈ r.D x := by
  obtain ⟨_,_,_,_,_,i,_⟩ := r.pair x
  exact r.opMem i

theorem outer_unique (p : r.Outer x y) (q : r.Outer x z) : y = z := by
  classical
  obtain ⟨a,i,b,j,n,t,l⟩ := r.pair x
  have ya : y ≠ a := fun e => p.2 (e.symm ▸ t)
  have yb : y ≠ b := fun e => p.2 (e.symm ▸ l)
  have za : z ≠ a := fun e => q.2 (e.symm ▸ t)
  have zb : z ≠ b := fun e => q.2 (e.symm ▸ l)
  by_contra ne
  have le := card_le_card (show ({y,z,a,b} : Finset V) ⊆ r.C x from
    insert_subset p.1 (insert_subset q.1 (insert_subset i (singleton_subset_iff.mpr j))))
  rw [r.size,card_insert_of_not_mem (by simp [ne,ya,yb]),card_eq_three.mpr ⟨_,_,_,za,zb,n,rfl⟩] at le
  omega

theorem outer_change (p : r.Outer x y) (e : r.C x = r.C z) : r.Outer z y :=
  ⟨e ▸ p.1,(r.sameD e) ▸ p.2⟩

theorem turn (p : r.Outer x y) : ∃ t, r.Outer y t ∧ r.C t = r.C x := by
  obtain ⟨t,i,e⟩ := r.reverseCol p.1
  exact ⟨t,⟨i,fun m => p.2 (r.opposite (e.symm.trans m)).2.2.symm⟩,e⟩

theorem receives (p : r.Outer x y) : r.Center y := by
  obtain ⟨t,i,e⟩ := r.turn p
  exact ⟨_,i,e.symm ▸ p.1⟩

theorem send (p : r.Outer x y) (h : r.Center x) : x ∈ r.C y := by
  obtain ⟨_,a,k⟩ := h
  exact (r.outer_unique a p) ▸ k

theorem occupied (h : r.Center x) : ∃ y, g x y ∧ y ∉ r.C x ∧ x ∈ r.C y := by
  obtain ⟨t,p,m⟩ := h
  obtain ⟨y,n,e⟩ := r.mate t
  have k : x ∈ r.C y := e ▸ m
  exact ⟨_,r.v.s.2 _ _ (r.edge k),fun i => p.2 (r.repeated p.1 i n e),k⟩

theorem empty_end (h : g x z) (p : r.Blank x z) : ¬r.Center x := by
  intro c
  obtain ⟨y,e,k,m⟩ := r.occupied c
  exact p.2 (r.spare e k h p.1 ▸ m)

theorem asymm (i : y ∈ r.C x) (j : x ∉ r.C y) : r.Outer x y :=
  ⟨i,fun e => j (r.opposite e).1⟩

theorem unique_center (e : r.C x = r.C y) (a : r.Center x) (b : r.Center y) : x = y := by
  by_contra n
  obtain ⟨t,i,h⟩ := a
  have k := r.send (r.outer_change i e) b
  have m := r.repeated h k n e
  exact i.2 (r.opposite m).2.2.symm

theorem outer_two (p : r.Outer x y) : ∃ a ∈ r.C x, ∃ b ∈ r.C x,
    a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ r.C a = r.D x ∧ r.C b = r.D x := by
  obtain ⟨a,i,b,j,n,t,l⟩ := r.pair x
  exact ⟨_,i,_,j,n,fun e => p.2 (e ▸ t),fun e => p.2 (e ▸ l),t,l⟩

theorem full (h : ¬∃ y, r.Outer x y) (i : a ∈ r.C x) : ¬r.Center a := by
  intro u
  obtain ⟨t,j,_⟩ := u
  have rep (z) (k : z ∈ r.C x) : r.C z = r.D x := Classical.byContradiction fun n => h ⟨_,k,n⟩
  have all (w) (l : w ∈ r.C x) : g t w :=
    r.v.s.2 _ _ (r.edge (show t ∈ r.C w by rw [rep _ l,← rep _ i]; exact j.1))
  have tx : t ≠ x := fun eq => j.2 (eq.symm ▸ (r.opposite (rep _ i)).2.2.symm)
  have H : Triple.Rich g t x := by
    obtain ⟨u,f,v,d,w,b',o,q,s⟩ := two_lt_card.mp (show 2 < (r.C x).card by rw [r.size]; decide)
    exact ⟨tx,u,v,w,⟨all _ f,r.edge f⟩,⟨all _ d,r.edge d⟩,⟨all _ b',r.edge b'⟩,o,q,s⟩
  have incl : r.C x ⊆ r.C t := fun w l => r.fill H ⟨all _ l,r.edge l⟩
  exact j.2 ((eq_of_subset_of_card_le incl ((r.size t).trans (r.size x).symm).le).symm.trans
    (r.opposite (rep _ i)).2.2.symm)

end Blocks
end Quartic.B1
