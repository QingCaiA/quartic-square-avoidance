import Quartic.Front
namespace Quartic
open Finset
namespace Strip
variable {V : Type} {g : V → V → Prop} {n : ℕ} (L : Strip g n)
  {i j k : ℤ} {b c d : Bool} {x y : V}

variable [DecidableEq V] {S T : Finset V} {q : ℕ}

def Contains (S : Finset V) := ∀ (i : ℤ), 0 ≤ i → i ≤ n → ∀ b, L.v i b ∈ S

theorem degThree (s : Simple g) (a : L.Contains S) (t : Site n i) (b : Bool) :
    3 ≤ localDeg g S (L.v i b) ∧
    (localDeg g S (L.v i b) ≤ 3 → ∀ x ∈ S, g (L.v i b) x →
      ∃ j c, Near i b j c ∧ x = L.v j c) := by
  classical
  obtain ⟨u,v,w⟩ := L.distinct (b := b) t
  have l := t.1
  have r := t.2
  let U : Finset V := {L.v (i-1) b,L.v (i+1) b,L.v i (!b)}
  have m : U.card = 3 := by simp [U,u,v,w]
  have sub : U ⊆ S.filter (g (L.v i b)) := by
    intro z h
    simp only [U,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨a _ (by omega) (by omega) _,L.basic s t (.inr ⟨.inl rfl,rfl⟩)⟩
    · exact mem_filter.mpr ⟨a _ (by omega) (by omega) _,L.basic s t (.inr ⟨.inr rfl,rfl⟩)⟩
    exact mem_filter.mpr ⟨a _ (by omega) (by omega) _,L.cross s t _⟩
  unfold localDeg
  refine ⟨m ▸ card_le_card sub,?_⟩
  intro h x hx p
  have eq := eq_of_subset_of_card_le sub (h.trans m.ge)
  have f : x ∈ U := eq.symm ▸ (mem_filter.mpr ⟨hx,p⟩ : x ∈ S.filter (g (L.v i b)))
  simp only [U,mem_insert,mem_singleton] at f
  rcases f with rfl|rfl|rfl
  · exact ⟨_,_,.inr ⟨.inl rfl,rfl⟩,rfl⟩
  · exact ⟨_,_,.inr ⟨.inr rfl,rfl⟩,rfl⟩
  exact ⟨_,_,.inl ⟨rfl,by cases b <;> decide⟩,rfl⟩

variable [Fintype V]

theorem one_rail (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T) (m : Peak g T S)
    (il : 2 ≤ i) (ir : i+2 < n)
    (h : ∀ j : ℤ, i-1 ≤ j → j ≤ i+2 → ∀ c, localDeg g S (L.v j c) ≤ 3)
    (b : Bool) : Only g (L.v i b) (L.v (i+1) b) (L.v (i+1) (!b)) (L.v i (!b)) := by
  have s := u.1
  have A : L.Contains S := fun j p r c => m.1 (a j p r c)
  have left := L.degThree s A (i := i) ⟨by omega,by omega⟩ b
  have right := L.degThree s A (i := i+1) ⟨by omega,by omega⟩ b
  intro z t p
  obtain ⟨it,iz⟩ := m.stays u l (A _ (by omega) (by omega) _) (A _ (by omega) (by omega) _)
    left.1 right.1 p
  obtain ⟨j,c,hj,rfl⟩ := left.2 (h _ (by omega) (by omega) _) _ it (s.2 _ _ p.d)
  obtain ⟨k,d,hk,rfl⟩ := right.2 (h _ (by omega) (by omega) _) _ iz p.b
  unfold Near at hj hk
  obtain ⟨w,f,v,e⟩ := (L.degThree s A (i := k) ⟨by omega,by omega⟩ d).2
    (h _ (by omega) (by omega) _) _ it p.c
  unfold Near at v
  obtain ⟨rfl,rfl⟩ := L.inj (by omega) (by omega) (by omega) (by omega) e
  have nj : ¬(j = i+1 ∧ c = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.f rfl
  have nk : ¬(k = i ∧ d = b) := by
    rintro ⟨rfl,rfl⟩
    exact p.e rfl
  have out : j = i ∧ k = i+1 ∧ c = (!b) ∧ d = (!b) := by
    cases c <;> cases b <;> cases d <;> simp at hj hk v nj nk ⊢ <;> omega
  obtain ⟨rfl,rfl,hc,hd⟩ := out
  rw [hc,hd]
  exact ⟨rfl,rfl⟩

theorem boost (u : Critical g q) (l : 13 ≤ q) (a : L.Contains T) (m : Peak g T S)
    (il : 2 ≤ i) (ir : i+2 < n) :
    ∃ j : ℤ, i-1 ≤ j ∧ j ≤ i+2 ∧ ∃ c, 4 ≤ localDeg g S (L.v j c) := by
  by_contra none
  have h (j : ℤ) (p : i-1 ≤ j) (r : j ≤ i+2) (c) : localDeg g S (L.v j c) ≤ 3 :=
    Nat.le_of_not_lt (fun z => none ⟨j,p,r,c,z⟩)
  have x := L.one_rail u l a m il ir h false
  have y := L.one_rail u l a m il ir h true
  have s := u.1
  have p : Quad g (L.v i false) (L.v (i+1) false) (L.v (i+1) true) (L.v i true) :=
    ⟨L.rail _ (by omega) (by omega) _,L.rung _ (by omega) (by omega),
      s.2 _ _ (L.rail _ (by omega) (by omega) _),s.2 _ _ (L.rung _ (by omega) (by omega)),
      fun e => by have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega,
      fun e => by have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1; omega⟩
  exact no_private u l p x (fun {_ _} e => (y (e.rev s)).symm)

end Strip
end Quartic
