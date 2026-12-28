import Quartic.PoleSigns
import Quartic.PolePaint

namespace Quartic.B1.Blocks
open Finset
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {x y z a b c : V} (r : Blocks g)

noncomputable def U (x : V) : UnitId V := {r.C x,r.D x}

theorem sameU (h : r.C x = r.C y) : r.U x = r.U y := by
  rw [U,U,h,r.sameD h]

theorem oppU (e : r.C y = r.D x) : r.U x = r.U y := by
  rw [U,U,(r.opposite e).2.2,e,pair_comm]

theorem inU (h : r.U x = r.U y) : r.C x = r.C y ∨ r.C x = r.D y := by
  have m : r.C x ∈ r.U y := by rw [← h]; exact mem_insert_self _ _
  simpa only [U,mem_insert,mem_singleton] using m

theorem different (i : r.Outer x y) : r.U x ≠ r.U y :=
  fun e => (r.inU e.symm).elim (r.other i.1) i.2

def Adj (X Y : UnitId V) := ∃ x y, r.Outer x y ∧ r.U x = X ∧ r.U y = Y

theorem local_edge (i : r.Outer x y) : r.Adj (r.U x) (r.U y) := ⟨_,_,i,rfl,rfl⟩

theorem simple : Simple r.Adj := by
  constructor
  · rintro _ ⟨x,y,i,e,f⟩
    exact r.different i (e.trans f.symm)
  rintro _ _ ⟨x,y,i,rfl,rfl⟩
  obtain ⟨z,k,m⟩ := r.turn i
  exact ⟨_,_,k,rfl,r.sameU m⟩

theorem degree : AtMost r.Adj 2 := by
  classical
  intro X S h
  have owner (Y) (j : Y ∈ S) : ∃ C ∈ X, ∃ x y, r.Outer x y ∧ r.C x = C ∧ r.U y = Y := by
    obtain ⟨x,y,i,l,m⟩ := h _ j
    exact ⟨_,l ▸ (mem_insert_self (r.C x) {r.D x}),_,_,i,rfl,m⟩
  by_cases n : S.Nonempty
  · obtain ⟨Y,hY⟩ := n
    obtain ⟨u,w,_,l,_⟩ := h Y hY
    choose! f pin use using owner
    have inj : Set.InjOn f ↑S := by
      intro A i B j eq
      obtain ⟨x,a,m,d,e⟩ := use A i
      obtain ⟨y,b,t,k,p⟩ := use B j
      have v := r.outer_unique (r.outer_change m (d.trans (eq.trans k.symm))) t
      exact e.symm.trans ((congrArg r.U v).trans p)
    have sz : X.card ≤ 2 := by rw [← l]; exact card_le_two
    exact (card_le_card_of_injOn f (fun Y j => pin Y j) inj).trans sz
  rw [not_nonempty_iff_eq_empty.mp n]
  simp

theorem palette [Fintype V] : ∃ p q, Swatch r.Adj p q :=
  swatch_exists r.simple r.degree

end Quartic.B1.Blocks
