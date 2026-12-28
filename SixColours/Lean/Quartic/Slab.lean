import Quartic.Interval
namespace Quartic
open Finset
namespace Comb
namespace Interval

variable {n m : ℕ} (D : Interval n m) (i : Fin (n+1)) {a : ℤ}

private theorem four {V : Type} [DecidableEq V] {g : V → V → Prop} {S : Finset V}
    {x b c d e : V} (ab : g x b) (ac : g x c) (ad : g x d) (ae : g x e)
    (ib : b ∈ S) (ic : c ∈ S) (id : d ∈ S) (ie : e ∈ S)
    (p : b ≠ c) (q : b ≠ d) (r : b ≠ e) (s : c ≠ d) (t : c ≠ e) (u : d ≠ e) :
    4 ≤ localDeg g S x := by
  classical
  have sub : ({b,c,d,e} : Finset V) ⊆ S.filter (g x) :=
    insert_subset (mem_filter.mpr ⟨ib,ab⟩) (insert_subset (mem_filter.mpr ⟨ic,ac⟩)
      (insert_subset (mem_filter.mpr ⟨id,ad⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ie,ae⟩))))
  have k := card_le_card sub
  rw [show ({b,c,d,e} : Finset V).card = 4 by simp [p,q,r,s,t,u]] at k
  exact k

theorem base_four (l : 1 ≤ a) (h : a+1 ≤ m) (v : Fin 2) :
    4 ≤ localDeg graph (D.slab i) (D.pt i a 0 v) := by
  have z : graph (D.pt i a 0 v) (D.pt i a 0 (other v)) :=
    edge _ (.inl ⟨rfl,diff v⟩)
  have p := D.rail i (a := a) (b := a-1) (by omega) (by omega)
    (by omega) (by omega) (by omega) v
  have q := D.rail i (a := a) (b := a+1) (by omega) (by omega)
    (by omega) (by omega) (by omega) v
  apply four z (D.spoke i a v) p q <;>
    first | exact D.inside i (by omega) (by omega) _ _
          | (intro e; have := D.eq_point i (by omega) (by omega) (by omega) (by omega) e; omega)

theorem tooth_four (l : 2 ≤ a) (h : a+2 ≤ m) :
    4 ≤ localDeg graph (D.slab i) (D.pt i a 1 0) := by
  have p := D.chord i (a := a) (b := a-2) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have q := D.chord i (a := a) (b := a+2) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  apply four (D.cross i a 1) (simple.2 _ _ (D.spoke i a 0)) p q <;>
    first | exact D.inside i (by omega) (by omega) _ _
          | (intro e; have := D.eq_point i (by omega) (by omega) (by omega) (by omega) e; omega)

theorem two (l : 0 ≤ a) (h : a ≤ m) (u v : Fin 2) :
    2 ≤ localDeg graph (D.slab i) (D.pt i a u v) := by
  have p : graph (D.pt i a u v) (D.pt i a u (other v)) := edge _ (.inl ⟨rfl,diff v⟩)
  have q : graph (D.pt i a u v) (D.pt i a (other u) v) :=
    edge _ (tree_adj (show tree (D.f a,u) (D.f a,other u) from
      ⟨.inl ⟨rfl,diff u⟩,fun w => diff u (w.1.trans w.2.symm)⟩) v)
  exact two_neighbours (D.inside i l h _ _) (D.inside i l h _ _) p q
    fun e => diff u (D.eq_point i l h l h e).2.1

theorem hot (l : 1 ≤ a) (h : a+1 ≤ m) : Hot graph (D.pt i a 0 0) := by
  classical
  have active (v : Fin 2) : ¬LowAt graph (D.pt i a 0 v) := by
    intro low
    have p := D.base_four i l h v
    have q := low ((D.slab i).filter (graph (D.pt i a 0 v))) fun _ j => (mem_filter.mp j).2
    unfold localDeg at p
    omega
  exact ⟨_,D.cross i a 0,active _,active _⟩

theorem mass : 14*(m+1) ≤ volume graph (D.slab i) + 24 := by
  classical
  let B : Finset ℕ := {0,1,m-1,m}
  let f := localDeg graph (D.slab i)
  have small : B.card ≤ 4 := by
    have p := card_insert_le 0 {1,m-1,m}
    have t := card_insert_le 1 {m-1,m}
    have l : ({m-1,m} : Finset ℕ).card ≤ 2 := card_le_two
    unfold B
    omega
  have point (a : ℕ) (r : a ∈ range (m+1)) :
      14 ≤ (∑ x ∈ D.column i a, f x) + if a ∈ B then 6 else 0 := by
    have h := mem_range.mp r
    obtain ⟨p,q,t,j,k,u⟩ := D.cells i a
    simp only [column,sum_insert (by simp [p,q,t] :
      D.pt i a 0 0 ∉ ({D.pt i a 0 1,D.pt i a 1 0,D.pt i a 1 1} : Finset (V n))),
      sum_insert (by simp [j,k] : D.pt i a 0 1 ∉ ({D.pt i a 1 0,D.pt i a 1 1} : Finset (V n))),
      sum_insert (by simp [u] : D.pt i a 1 0 ∉ ({D.pt i a 1 1} : Finset (V n))),
      sum_singleton,f]
    have x := D.two i (a := a) (by omega) (by omega) 1 1
    split
    · have b := D.two i (a := a) (by omega) (by omega) 0 0
      have c := D.two i (a := a) (by omega) (by omega) 0 1
      have d := D.two i (a := a) (by omega) (by omega) 1 0
      omega
    rename_i out
    simp only [B,mem_insert,mem_singleton] at out
    have b := D.base_four i (a := a) (by omega) (by omega) 0
    have c := D.base_four i (a := a) (by omega) (by omega) 1
    have d := D.tooth_four i (a := a) (by omega) (by omega)
    omega
  have sum := sum_le_sum point
  have mul (a b : ℕ) : a • b = a*b := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,ih,Nat.succ_mul]
  rw [sum_const,mul,card_range,sum_add_distrib,← sum_biUnion (D.separate i),← sum_filter,
    sum_const,mul] at sum
  have s : ((range (m+1)).filter (· ∈ B)).card ≤ B.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  change 14*(m+1) ≤ (∑ x ∈ (range (m+1)).biUnion (D.column i), f x) + 24
  omega

end Interval
end Comb
end Quartic

