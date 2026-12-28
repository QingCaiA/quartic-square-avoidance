import Quartic.SixRows
namespace Quartic.Six.Rows
open Finset B1 Neon Triple
variable {V : Type} {g : V → V → Prop} {p x y z a b t : V} (r : Six.Rows g p)

def Pin (x y : V) := r.Outer x y ∧ x ∈ r.C y

theorem Pin.flip {r : Six.Rows g p} (i : r.Pin x y) : r.Pin y x :=
  ⟨⟨i.2,fun m => i.1.2 (r.opposite i.2 m).2.symm⟩,i.1.1⟩

theorem Pin.live {r : Six.Rows g p} (i : r.Pin x y) : x ≠ p := r.np i.1.1

theorem Pin.center {r : Six.Rows g p} (i : r.Pin x y) : r.Center x := ⟨y,i⟩

theorem pinMate (i : r.Pin x y) (d : y ≠ z) (e : r.C y = r.C z) :
    g x z ∧ z ∉ r.C x ∧ x ∈ r.C z :=
  ⟨r.v.s.2 _ _ (r.edge (e ▸ i.2 : x ∈ r.C z)),fun l => i.1.2 (r.repeated i.1.1 l d e),
    e ▸ i.2⟩

theorem used (c : r.Center x) : ∃ y, g x y ∧ y ∉ r.C x ∧ x ∈ r.C y := by
  obtain ⟨z,o,m⟩ := c
  obtain ⟨y,d,e⟩ := r.mate (r.np m)
  exact ⟨_,r.pinMate ⟨o,m⟩ d e⟩

theorem emptyEnd (h : g x z) (i : r.Blank x z) : ¬r.Center x := by
  rintro ⟨a,j,k⟩
  obtain ⟨y,e,l,m⟩ := r.used (show r.Center x from ⟨a,j,k⟩)
  exact i.2 (r.spare (r.np j.1) e l h i.1 ▸ m)

theorem pinUnique (i : r.Pin x y) (j : r.Pin x z) : y = z := by
  obtain ⟨a,d,e⟩ := r.mate i.flip.live
  obtain ⟨b,u,v⟩ := r.mate j.flip.live
  have l := r.pinMate i d e
  have m := r.pinMate j u v
  have eq := r.spare i.live l.1 l.2.1 m.1 m.2.1
  by_contra n
  exact i.1.2 (r.repeated i.1.1 j.1.1 n (e.trans ((congrArg r.C eq).trans v.symm)))

theorem outEither (i : r.Outer x a) (n : a ≠ p) (d : x ≠ y) (e : r.C x = r.C y) :
    r.Pin x a ∨ r.Pin y a := by
  by_cases j : x ∈ r.C a
  · exact .inl ⟨i,j⟩
  exact .inr ⟨r.outer_change i e,Classical.byContradiction fun k =>
    d (r.spare n (r.v.s.2 _ _ (r.edge i.1)) j
      (r.v.s.2 _ _ (r.edge (e ▸ i.1 : a ∈ r.C y))) k)⟩

theorem forkOuter (f : r.Fork x) (i : y ∈ r.C x) : r.Outer x y :=
  ⟨i,fun e => f.2 (r.regOf i e)⟩

theorem forkPair (f : r.Fork x) (d : x ≠ y) (e : r.C x = r.C y) [DecidableEq V] :
    ∃ a b, r.Pin x a ∧ r.Pin y b ∧ a ≠ b ∧ r.C x = {a,b,p} := by
  classical
  have cov {z} (i : z ∈ r.C x) (n : z ≠ p) := r.outEither (r.forkOuter f i) n d e
  have two : ∃ a ∈ r.C x, ∃ b ∈ r.C x, a ≠ b ∧ a ≠ p ∧ b ≠ p := by
    have t : 1 < ((r.C x).erase p).card := by
      by_cases m : p ∈ r.C x
      · rw [card_erase_of_mem m,r.size f.1]; decide
      rw [erase_eq_of_not_mem m,r.size f.1]; decide
    obtain ⟨a,i,b,j,l⟩ := one_lt_card.mp t
    exact ⟨a,(mem_erase.mp i).2,b,(mem_erase.mp j).2,l,(mem_erase.mp i).1,(mem_erase.mp j).1⟩
  obtain ⟨a,i,b,j,n,u,v⟩ := two
  have give {a b} (l : r.Pin x a) (m : r.Pin y b) (o : a ≠ b) : r.C x = {a,b,p} := by
    apply eq_of_subset_of_card_le
    · intro z iz
      by_cases h : z = p
      · simp [h]
      rcases cov iz h with k|k
      · simp [r.pinUnique k l]
      simp [r.pinUnique k m]
    rw [r.size f.1,card_eq_three.mpr ⟨_,_,_,o,l.flip.live,m.flip.live,rfl⟩]
  rcases cov i u with l|l <;> rcases cov j v with m|m
  · exact (n (r.pinUnique l m)).elim
  · exact ⟨_,_,l,m,n,give l m n⟩
  · exact ⟨_,_,m,l,n.symm,give m l n.symm⟩
  exact (n (r.pinUnique l m)).elim

theorem forkCenter (f : r.Fork x) : r.Center x := by
  classical
  obtain ⟨y,d,e⟩ := r.mate f.1
  obtain ⟨_,_,i,_⟩ := r.forkPair f d e
  exact i.center

theorem forkDrop (f : r.Fork x) : p ∈ r.C x := by
  classical
  obtain ⟨y,d,e⟩ := r.mate f.1
  obtain ⟨_,_,_,_,_,t⟩ := r.forkPair f d e
  simp [t]

theorem emptyReg (h : g x y) (n : x ≠ p) (e : r.Blank x y) : r.Reg x :=
  Classical.byContradiction fun j => r.emptyEnd h e (r.forkCenter ⟨n,j⟩)

theorem regSend (l : r.Reg x) (o : r.Outer x y) (c : r.Center x) : r.Pin x y := by
  obtain ⟨a,t,m⟩ := c
  exact ⟨o,r.outer_unique l t o ▸ m⟩

theorem regUnique (l : r.Reg x) (e : r.C x = r.C y) (a : r.Center x) (b : r.Center y) :
    x = y := by
  obtain ⟨z,t,m⟩ := a
  exact r.pinUnique (show r.Pin x z from ⟨t,m⟩).flip
    (r.regSend (r.regSame l e) (r.outer_change t e) b).flip

theorem terminal (l : r.Reg x) (d : p ∈ r.C x) : ¬r.Center x :=
  fun c => (r.regSend l (r.pOuter d) c).flip.live rfl

theorem loss (n : x ≠ p) : Drops g p x ↔ p ∈ r.C x := by
  obtain ⟨y,d,e⟩ := r.mate n
  have m := r.eqRich n d e
  rw [loss_iff r.v.localTest ((r.one p).mpr rfl) m]
  exact ⟨r.fill m,fun i => ⟨r.edge i,r.edge (e ▸ i : p ∈ r.C y)⟩⟩

theorem thin (d : p ∈ r.C x) (n : x ≠ y) (e : r.C x = r.C y)
    (u : x ≠ z) (v : r.C x = r.C z) : y = z :=
  uniqueMate r.v.s r.v.localTest ((r.one _).mpr rfl) ((r.loss (r.np d)).mpr d)
    (r.eqRich (r.np d) n e) (r.eqRich (r.np d) u v)

theorem notAcross (i : p ∈ r.C x) (j : a ∈ r.C x) (n : a ≠ p)
    (k : g p z) (l : g a z) : r.C x = r.C z := by
  obtain ⟨y,d,e⟩ := r.mate (r.np i)
  by_contra m
  exact (r.one _).mpr (rfl : p = p) ⟨a,n.symm,x,y,z,
    ⟨r.v.s.2 _ _ (r.edge i),r.v.s.2 _ _ (r.edge j)⟩,
    ⟨r.v.s.2 _ _ (r.edge (e ▸ i : p ∈ r.C y)),r.v.s.2 _ _ (r.edge (e ▸ j : a ∈ r.C y))⟩,
    ⟨k,l⟩,d,fun w => m (congrArg r.C w),fun w => m (e.trans (congrArg r.C w))⟩

end Quartic.Six.Rows

