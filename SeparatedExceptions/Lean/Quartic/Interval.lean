import Quartic.Bars
namespace Quartic
open Finset
namespace Comb

structure Interval (n m : ℕ) where
  f : ℤ → Fin (n+1)
  dist : ∀ {a b : ℤ}, 0 ≤ a → a ≤ m → 0 ≤ b → b ≤ m →
    ((f a).val : ℤ) - (f b).val = a-b ∨ ((f a).val : ℤ) - (f b).val = b-a

variable {n m : ℕ}

theorem interval_at (j : Fin (n+1)) (len : 2*m ≤ n) :
    ∃ D : Interval n m, D.f 0 = j := by
  by_cases r : j.val + m ≤ n
  · let f := fun i : ℤ => Tube.col n ((j.val : ℤ)+i)
    have w (i : ℤ) (p : 0 ≤ i) (t : i ≤ m) :
        ((f i).val : ℤ) = (j.val : ℤ)+i := Tube.val (by omega) (by omega)
    refine ⟨⟨f,?_⟩,?_⟩
    · intro a b l u h k
      left
      rw [w a l u,w b h k]
      omega
    change f 0 = j
    exact Fin.ext (by have := w 0 (by omega) (by omega); omega)
  let f := fun i : ℤ => Tube.col n ((j.val : ℤ)-i)
  have w (i : ℤ) (p : 0 ≤ i) (t : i ≤ m) :
      ((f i).val : ℤ) = (j.val : ℤ)-i := Tube.val (by omega) (by omega)
  refine ⟨⟨f,?_⟩,?_⟩
  · intro a b l u h k
    right
    rw [w a l u,w b h k]
    omega
  change f 0 = j
  exact Fin.ext (by have := w 0 (by omega) (by omega); omega)

namespace Interval
variable (D : Interval n m) (i : Fin (n+1)) {a b : ℤ}

noncomputable def pt (a : ℤ) (u v : Fin 2) := put i ((D.f a,u),v)

theorem eq_point {u v w z : Fin 2} (l : 0 ≤ a) (h : a ≤ m) (k : 0 ≤ b) (t : b ≤ m)
    (e : D.pt i a u v = D.pt i b w z) : a = b ∧ u = w ∧ v = z := by
  obtain ⟨f,r⟩ := Prod.mk.inj (inject _ e)
  obtain ⟨p,q⟩ := Prod.mk.inj f
  have := D.dist l h k t
  exact ⟨by omega,q,r⟩

theorem cross (a : ℤ) (u : Fin 2) : graph (D.pt i a u 0) (D.pt i a u 1) :=
  edge i (vertical_edge _)

theorem spoke (a : ℤ) (v : Fin 2) : graph (D.pt i a 0 v) (D.pt i a 1 v) :=
  edge i (tree_adj (show tree (D.f a,0) (D.f a,1) from
    ⟨.inl ⟨rfl,by change (0 : Fin 2) ≠ 1; decide⟩,
      fun h => (by decide : (0 : Fin 2) ≠ 1) h.1⟩) v)

theorem rail (l : 0 ≤ a) (h : a ≤ m) (k : 0 ≤ b) (t : b ≤ m)
    (gap : a+1 = b ∨ b+1 = a) (v : Fin 2) :
    graph (D.pt i a 0 v) (D.pt i b 0 v) := by
  have r := D.dist l h k t
  apply edge
  apply tree_adj
  exact ⟨.inr ⟨rfl,by simp only [Fin.val_zero]; omega⟩,
    fun w => (by decide : (0 : Fin 2) ≠ 1) w.1⟩

theorem chord (l : 0 ≤ a) (h : a ≤ m) (k : 0 ≤ b) (t : b ≤ m)
    (gap : a+2 = b ∨ b+2 = a) :
    graph (D.pt i a 1 0) (D.pt i b 1 0) := by
  have r := D.dist l h k t
  apply edge
  exact .inr ⟨.inr ⟨rfl,by simp only [Fin.val_one]; omega⟩,rfl,
    fun w => (by decide : (0 : Fin 2) ≠ 1) w.1.2⟩

noncomputable def column (a : ℕ) : Finset (V n) :=
  {D.pt i a 0 0, D.pt i a 0 1, D.pt i a 1 0, D.pt i a 1 1}

noncomputable def slab := (range (m+1)).biUnion (D.column i)

theorem member (a : ℕ) (x : V n) :
    x ∈ D.column i a ↔ ∃ u v, x = D.pt i a u v := by
  simp only [column,mem_insert,mem_singleton]
  constructor
  · rintro (e|e|e|e) <;> exact ⟨_,_,e⟩
  rintro ⟨u,v,rfl⟩
  rcases show u = 0 ∨ u = 1 by omega with rfl|rfl <;>
    rcases show v = 0 ∨ v = 1 by omega with rfl|rfl <;> simp

theorem inside (l : 0 ≤ a) (h : a ≤ m) (u v : Fin 2) : D.pt i a u v ∈ D.slab i :=
  mem_biUnion.mpr ⟨a.toNat,mem_range.mpr (by omega),
    (D.member i _ _).mpr ⟨u,v,by rw [Int.toNat_of_nonneg l]⟩⟩

theorem separate : (range (m+1)).toSet.PairwiseDisjoint (D.column i) := by
  intro j hj l hl n
  change Disjoint (D.column i j) (D.column i l)
  rw [disjoint_left]
  intro x a b
  obtain ⟨u,v,rfl⟩ := (D.member i _ _).mp a
  obtain ⟨w,z,e⟩ := (D.member i _ _).mp b
  have p := mem_range.mp hj
  have q := mem_range.mp hl
  have := (D.eq_point i (by omega) (by omega) (by omega) (by omega) e).1
  omega

theorem cells (a : ℕ) :
    D.pt i a 0 0 ≠ D.pt i a 0 1 ∧ D.pt i a 0 0 ≠ D.pt i a 1 0 ∧
    D.pt i a 0 0 ≠ D.pt i a 1 1 ∧ D.pt i a 0 1 ≠ D.pt i a 1 0 ∧
    D.pt i a 0 1 ≠ D.pt i a 1 1 ∧ D.pt i a 1 0 ≠ D.pt i a 1 1 := by
  simp [pt,(inject i).eq_iff]

theorem count : (D.slab i).card = (m+1)*4 := by
  have sz (a : ℕ) : (D.column i a).card = 4 := by
    obtain ⟨p,q,r,s,t,u⟩ := D.cells i a
    simp [column,p,q,r,s,t,u]
  unfold slab
  rw [card_biUnion (D.separate i)]
  simp only [sz,sum_const,card_range]
  have mul (a b : ℕ) : a • b = a*b := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,ih,Nat.succ_mul]
  exact mul _ _

end Interval
end Comb
end Quartic

