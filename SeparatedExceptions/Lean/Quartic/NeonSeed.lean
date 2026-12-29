import Quartic.PoleCycles
/-! Adapted from B1.PolePaint. Keep two prescribed vertices distinct unless
the two equations for a shared pair force their swatches to agree. -/
namespace Quartic.Neon
open Finset B1
variable {I : Type} {R : I → I → Prop} {a b : I}

def Twins (R : I → I → Prop) (a b : I) :=
  ∃ i j, i ≠ j ∧ R a i ∧ R a j ∧ R b i ∧ R b j

theorem seeded [DecidableEq I] (s : Simple R) (d : AtMost R 2) (ne : a ≠ b) (A : Finset I) :
    ∃ p : I → Fin 3, p a ≠ p b ∧ ∀ x ∈ insert a (insert b A), ∀ y ∈ insert a (insert b A),
      R x y → p x ≠ p y := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    let p : I → Fin 3 := fun i => if i = a then 0 else 1
    have h : p a ≠ p b := by simp [p,ne.symm]
    refine ⟨p,h,?_⟩
    intro x m y n k
    simp only [mem_insert,not_mem_empty,or_false] at m n
    rcases m with rfl|rfl <;> rcases n with rfl|rfl <;>
      first | exact h | exact h.symm | exact (s.1 _ k).elim
  | @insert i S _ ih =>
    rw [insert_comm b i,insert_comm a i]
    let T := insert a (insert b S)
    by_cases hi : i ∈ T
    · rw [insert_eq_of_mem hi]; exact ih
    obtain ⟨p,v,k⟩ := ih
    let B := T.filter (R i)
    have l : (B.image p).card < (univ : Finset (Fin 3)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (d i _ (fun _ m => (mem_filter.mp m).2))) (by decide)
    obtain ⟨z,_,out⟩ := not_subset.mp
      (show ¬(univ : Finset (Fin 3)) ⊆ B.image p from fun e => (not_le_of_gt l) (card_le_card e))
    have away {y} (m : y ∈ T) (r : R i y) : z ≠ p y :=
      fun e => out (mem_image.mpr ⟨y,mem_filter.mpr ⟨m,r⟩,e.symm⟩)
    have other {x} (j : x ∈ T) : x ≠ i := fun e => hi (e ▸ j)
    refine ⟨fun x => if x = i then z else p x,?_,?_⟩
    · simpa only [if_neg (other (x := a) (by simp [T])),
        if_neg (other (x := b) (by simp [T]))] using v
    intro x m y n r
    rcases mem_insert.mp m with rfl|mx <;> rcases mem_insert.mp n with rfl|ny
    · exact (s.1 _ r).elim
    · simpa only [if_pos rfl,if_neg (other ny)] using away ny r
    · simpa only [if_pos rfl,if_neg (other mx)] using (away mx (s.2 _ _ r)).symm
    simp only [if_neg (other mx),if_neg (other ny)]
    exact k _ mx _ ny r

theorem splitSwatch [Fintype I] (s : Simple R) (d : AtMost R 2) (ne : a ≠ b)
    (nt : ¬ Twins R a b) : ∃ p q, Swatch R p q ∧ p a ≠ p b := by
  classical
  obtain ⟨f,v,u⟩ := seeded s d ne univ
  simp only [insert_eq_of_mem (mem_univ _)] at u
  let N := fun x => univ.filter (R x)
  have mem {x y} : y ∈ N x ↔ R x y := by simp [N]
  have bound (x) : (N x).card ≤ 2 := d x _ (fun _ m => mem.mp m)
  have dist (i : (N a).card = 2) (h : N a = N b) : False := by
    obtain ⟨j,m,k,n,w⟩ := one_lt_card.mp (show 1 < (N a).card by omega)
    exact nt ⟨j,k,w,mem.mp m,mem.mp n,mem.mp (h ▸ m),mem.mp (h ▸ n)⟩
  have root (A : Finset I) : ∃ c : Fin 3, ((∃ x, N x = A) → ∃ x, N x = A ∧ f x = c) ∧
      (N a = A → c = f a) ∧ (N b = A → A.card = 2 → c = f b) := by
    by_cases i : N a = A
    · exact ⟨f a,fun _ => ⟨a,i,rfl⟩,fun _ => rfl,
        fun k m => (dist (i.symm ▸ m) (i.trans k.symm)).elim⟩
    by_cases j : N b = A
    · exact ⟨f b,fun _ => ⟨b,j,rfl⟩,fun h => (i h).elim,fun _ _ => rfl⟩
    by_cases e : ∃ x, N x = A
    · obtain ⟨x,k⟩ := e
      exact ⟨f x,fun _ => ⟨x,k,rfl⟩,fun h => (i h).elim,fun h => (j h).elim⟩
    exact ⟨0,fun h => (e h).elim,fun h => (i h).elim,fun h => (j h).elim⟩
  choose g w using root
  let p := fun x => if (N x).card = 2 then g (N x) else f x
  have pa : p a = f a := by simp [p,(w _).2.1 rfl]
  have pb : p b = f b := by unfold p; split; exact (w _).2.2 rfl (by assumption); rfl
  have owner (x) : ∃ y, N y = N x ∧ f y = p x := by
    unfold p
    split
    · exact (w _).1 ⟨x,rfl⟩
    exact ⟨x,rfl,rfl⟩
  have proper {x y} (i : R x y) : p x ≠ p y := by
    obtain ⟨l,m,t⟩ := owner x
    obtain ⟨j,k,h⟩ := owner y
    have ly : R l y := mem.mp (m.symm ▸ mem.mpr i : y ∈ N l)
    have jl : R j l := mem.mp (k.symm ▸ mem.mpr (s.2 _ _ ly) : l ∈ N j)
    rw [← t,← h]
    exact u _ (mem_univ _) _ (mem_univ _) (s.2 _ _ jl)
  have diff (A : Finset I) : A.card ≤ 2 → ∃ c : Fin 3,
      (∀ x ∈ A, c ≠ p x) ∧ ∀ z, N z = A → A.card = 2 → c = p z := by
    intro h
    by_cases e : ∃ z, N z = A ∧ A.card = 2
    · obtain ⟨z,rfl,j⟩ := e
      refine ⟨p z,fun _ i => proper (mem.mp i),?_⟩
      intro y i _
      simp [p,i,j]
    have l : ¬(univ : Finset (Fin 3)) ⊆ A.image p := by
      intro k
      have t := (card_le_card k).trans (card_image_le.trans h)
      rw [card_univ,Fintype.card_fin] at t
      omega
    obtain ⟨c,_,m⟩ := not_subset.mp l
    exact ⟨c,fun x i j => m (mem_image.mpr ⟨x,i,j.symm⟩),fun z i j => (e ⟨z,i,j⟩).elim⟩
  have ex (A : Finset I) : ∃ c : Fin 3, A.card ≤ 2 →
      (∀ x ∈ A, c ≠ p x) ∧ ∀ z, N z = A → A.card = 2 → c = p z := by
    by_cases h : A.card ≤ 2
    · obtain ⟨c,k⟩ := diff A h
      exact ⟨c,fun _ => k⟩
    exact ⟨0,fun k => (h k).elim⟩
  choose q spec using ex
  refine ⟨p,fun x y => q {x,y},⟨fun {_ _} => proper,fun x y => congrArg q (Finset.pair_comm x y),
    fun x y => (spec _ card_le_two).1 _ (mem_insert_self x {y}),?_⟩,by rw [pa,pb]; exact v⟩
  intro x y z neq i j
  apply (spec _ card_le_two).2 _ _ (card_pair neq)
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem.mpr (s.2 _ _ i))
    (singleton_subset_iff.mpr (mem.mpr (s.2 _ _ j))))
  rw [card_pair neq]
  exact bound z

end Quartic.Neon
