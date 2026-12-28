import Quartic.Width
namespace Quartic
open Finset
namespace Tube

abbrev Point (n : ℕ) := Fin (n+1) × Fin 3
variable {n : ℕ} {x y z t : Point n}

def Adj (x y : Point n) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.2 = y.2 ∧ (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val))

theorem simple : Simple (Adj (n := n)) := by
  constructor
  · intro x
    unfold Adj
    omega
  intro x y
  unfold Adj
  omega

noncomputable def col (n : ℕ) (i : ℤ) : Fin (n+1) :=
  ⟨min i.toNat n,by omega⟩

theorem val {i : ℤ} (a : 0 ≤ i) (b : i ≤ n) : ((col n i).val : ℤ) = i := by
  unfold col
  simp only
  omega

noncomputable def slice (i : Fin (n+1)) := (univ : Finset (Fin 3)).image
  (fun j => (i,j))

theorem on {i : Fin (n+1)} : x ∈ slice i ↔ x.1 = i := by
  constructor
  · intro u
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    rfl
  intro h
  exact mem_image.mpr ⟨x.2,mem_univ _,Prod.ext h.symm rfl⟩

theorem three (i : Fin (n+1)) : (slice i).card = 3 := by
  unfold slice
  rw [card_image_of_injective _ (by intro a b e; exact (Prod.mk.inj e).2)]
  simp

noncomputable def back (x : Point n) := (col n ((x.1.val : ℤ)-1),x.2)
noncomputable def forth (x : Point n) := (col n ((x.1.val : ℤ)+1),x.2)

theorem at_most : AtMost (Adj (n := n)) 4 := by
  intro x S h
  let B := (slice x.1).erase x
  have b : B.card = 2 := by
    unfold B
    rw [card_erase_of_mem (on.mpr rfl),three]
  have sub : S ⊆ insert (back x) (insert (forth x) B) := by
    intro y m
    rw [mem_insert,mem_insert]
    rcases h y m with ⟨i,j⟩|⟨i,j|j⟩
    · exact .inr (.inr (mem_erase.mpr ⟨fun e => j (e ▸ rfl),on.mpr i.symm⟩))
    · have a := val (n := n) (i := (x.1.val : ℤ)+1) (by omega) (by omega)
      exact .inr (.inl (Prod.ext (Fin.ext (by unfold forth; simp only; omega)) i.symm))
    have a := val (n := n) (i := (x.1.val : ℤ)-1) (by omega) (by omega)
    exact .inl (Prod.ext (Fin.ext (by unfold back; simp only; omega)) i.symm)
  have p := card_insert_le (back x) (insert (forth x) B)
  have r := card_insert_le (forth x) B
  exact (card_le_card sub).trans (by omega)

theorem interior (l : 0 < x.1.val) (r : x.1.val < n) :
    4 ≤ localDeg Adj univ x := by
  classical
  have a := val (n := n) (i := (x.1.val : ℤ)+1) (by omega) (by omega)
  have b := val (n := n) (i := (x.1.val : ℤ)-1) (by omega) (by omega)
  have p : Adj x (back x) := .inr ⟨rfl,.inr (by unfold back; simp only; omega)⟩
  have t : Adj x (forth x) := .inr ⟨rfl,.inl (by unfold forth; simp only; omega)⟩
  have m : back x ≠ forth x := by
    intro eq
    have c := congrArg (fun z : Point n => z.1.val) eq
    unfold back forth at c
    simp only at c
    omega
  let B := (slice x.1).erase x
  have ib : back x ∉ B := by
    intro k
    have e := on.mp (mem_erase.mp k).2
    unfold back at e
    simp only at e
    omega
  have ip : forth x ∉ B := by
    intro k
    have e := on.mp (mem_erase.mp k).2
    unfold forth at e
    simp only at e
    omega
  have sz : B.card = 2 := by
    unfold B
    rw [card_erase_of_mem (on.mpr rfl),three]
  have sub : insert (back x) (insert (forth x) B) ⊆ univ.filter (Adj x) := by
    intro y k
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mem_insert,mem_insert] at k
    rcases k with rfl|rfl|k
    · exact p
    · exact t
    obtain ⟨ne,i⟩ := mem_erase.mp k
    exact .inl ⟨(on.mp i).symm,fun e => ne (Prod.ext (on.mp i) e.symm)⟩
  have c := card_le_card sub
  rw [card_insert_of_not_mem (by simp [m,ib]),card_insert_of_not_mem ip,sz] at c
  exact c

theorem bags : OrderedBags (Adj (n := n)) (fun _ => True) 6 := by
  refine ⟨fun x => x.1.val,?_⟩
  intro x _
  let i := col n ((x.1.val : ℤ)-1)
  refine ⟨fun y => x.1.val ≤ y.1.val,slice x.1 ∪ slice i,le_rfl,?_,?_,?_,?_⟩
  · have t := card_union_le (slice x.1) (slice i)
    rw [three,three] at t
    exact t
  · intro y a b
    exact mem_union_left _ (on.mpr (Fin.ext (Nat.le_antisymm b a)))
  · intro z a _ y _ e o
    unfold Adj at e
    have h := val (n := n) (i := (x.1.val : ℤ)-1) (by omega) (by omega)
    exact mem_union_right _ (on.mpr (Fin.ext (by unfold i; omega)))
  exact fun _ _ _ _ _ _ h => h

end Tube
end Quartic

