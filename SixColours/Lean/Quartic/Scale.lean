import Quartic.Separation

namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {A : Finset (Part V)} {k w q : ℕ} {W : V → Prop}

/-- The width obstruction holds even for a proposed family not obtained
from a colouring. -/
theorem Family.width (a : Family g k q A) (s : Simple g) (d : AtMost g 4) (pos : 0 < q)
    (inW : ∀ M ∈ A, ∀ x ∈ support M, W x) (ord : OrderedBags g W w) : q < 4*w := by
  classical
  have nz (M : Part V) (i : M ∈ A) : (support M).Nonempty := by
    have := a.size M i
    obtain ⟨e,h⟩ := card_pos.mp (show 0 < M.card by omega)
    obtain ⟨x,y,_,rfl⟩ := a.live M i e h
    exact ⟨x,in_support.mpr ⟨_,h,by simp⟩⟩
  obtain ⟨M,i,B,b,c⟩ := bag_meet ord pos a.hard nz inW a.connected
  have get (e : Edge V) : ∃ N : Part V, ∀ D ∈ A, e ∈ D → N = D := by
    by_cases h : ∃ D ∈ A, e ∈ D
    · obtain ⟨N,j,l⟩ := h
      exact ⟨N,fun D m k => Classical.byContradiction fun ne =>
        disjoint_left.mp (a.apart _ j _ m ne) l k⟩
    exact ⟨∅,fun D m k => False.elim (h ⟨D,m,k⟩)⟩
  choose owner own_tag using get
  let D := B.biUnion fun x => (nbr g x).image fun y => owner {x,y}
  have sz : D.card ≤ B.card*4 := card_biUnion_le_card_mul _ _ _
    (fun x _ => card_image_le.trans (d x _ (fun _ h => adj.mp h)))
  have cov (N : Part V) (j : N ∈ A) (o : Over support M N) : N ∈ D := by
    obtain ⟨x,f,t⟩ := c N j o
    obtain ⟨e,m,xe⟩ := in_support.mp f
    obtain ⟨y,z,h,rfl⟩ := a.live N j e m
    refine mem_biUnion.mpr ⟨x,t,?_⟩
    rw [mem_insert,mem_singleton] at xe
    rcases xe with rfl|rfl
    · exact mem_image.mpr ⟨_,adj.mpr h,own_tag _ N j m⟩
    exact mem_image.mpr ⟨_,adj.mpr (s.2 _ _ h),by rw [pair_comm]; exact own_tag _ N j m⟩
  obtain ⟨x,f⟩ := nz M i
  have := a.hard.closed i D (cov M i ⟨x,f,f⟩) cov
  omega

namespace Tube
variable {n : ℕ}

noncomputable def initialStrip {m : ℕ} (le : m ≤ n) : Strip (Adj (n := n)) m where
  v := (ladder n).v
  inj := fun {_ _ _ _} a b c d => (ladder n).inj a (by omega) c (by omega)
  rung := fun i a b => (ladder n).rung i a (by omega)
  rail := fun i a b => (ladder n).rail i a (by omega)

theorem long_tube (hk : 2 ≤ k) (len : 4*k+1 ≤ n) :
    let g := Adj (n := n)
    Simple g ∧ AtMost g 4 ∧ Free g 5 ∧ OrderedBags g (fun _ => True) 6 ∧
    (∃ L : Strip g (4*k+1), Frequent L ∧ ∃ S, L.points ⊆ S ∧
      8*k+4 ≤ S.card ∧ 115*S.card ≤ 38*volume g S + 156) ∧
    (∀ q, 25 ≤ q → ¬ ∃ A, Family g k q A) := by
  have sz : (univ : Finset (Point n)).card = (n+1)*3 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have v := total (n := n)
  have f : Frequent (initialStrip len) := fun t a b => frequent (n := n) t a (by omega)
  refine ⟨simple,at_most,five,bags,⟨initialStrip len,f,univ,subset_univ _,by omega,?_⟩,?_⟩
  · omega
  rintro q h ⟨A,a⟩
  have := a.width simple at_most (by omega) (fun _ _ _ _ => trivial) bags
  omega

end Tube
end Quartic

