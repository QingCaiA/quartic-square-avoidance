import Quartic.Palette
namespace Quartic
open Finset

variable {V : Type} [DecidableEq V] {g r : V → V → Prop}
  {S T : Finset V} {x y z u v : V}

noncomputable def localDeg (g : V → V → Prop) (S : Finset V) (x : V) : ℕ := by
  classical exact (S.filter (g x)).card

noncomputable def volume (g : V → V → Prop) (S : Finset V) : ℕ :=
  ∑ x ∈ S, localDeg g S x

def SparseOn (g : V → V → Prop) (a b : ℕ) :=
  ∀ S : Finset V, b * volume g S ≤ a * S.card

omit [DecidableEq V] in
theorem SparseOn.mono {a b : ℕ} (h : SparseOn g a b) (sub : Below r g) : SparseOn r a b := by
  classical
  intro S
  apply le_trans _ (h S)
  apply Nat.mul_le_mul_left
  unfold volume
  apply sum_le_sum
  intro u _
  unfold localDeg
  apply card_le_card
  intro v m
  exact mem_filter.mpr ((mem_filter.mp m).imp_right fun p => sub p)

omit [DecidableEq V] in
theorem first_neighbour (a : x ∈ S) (p : g u x) : 1 ≤ localDeg g S u := by
  classical
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨a,p⟩⟩

theorem two_neighbours (a : x ∈ S) (b : y ∈ S) (p : g u x) (q : g u y)
    (d : x ≠ y) : 2 ≤ localDeg g S u := by
  classical
  rw [← card_pair d]
  apply card_le_card
  exact insert_subset (mem_filter.mpr ⟨a,p⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨b,q⟩))

theorem volume_insert (s : Simple g) (h : x ∉ S) :
    volume g (insert x S) = volume g S + 2 * localDeg g S x := by
  classical
  have a : localDeg g (insert x S) x = localDeg g S x := by
    simp [localDeg,filter_insert,s.1 x]
  have b (y : V) : localDeg g (insert x S) y = localDeg g S y + if g x y then 1 else 0 := by
    have eq : g x y ↔ g y x := ⟨s.2 _ _,s.2 _ _⟩
    by_cases p : g y x
    · simp [localDeg,filter_insert,eq,p,h]
    simp [localDeg,filter_insert,eq,p]
  have d : (∑ y ∈ S, if g x y then 1 else 0) = localDeg g S x := by
    rw [← sum_filter,sum_const]
    have idn (n : ℕ) : n • (1 : ℕ) = n := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul,ih]
    exact idn _
  unfold volume
  rw [sum_insert h,a,sum_congr rfl (fun y _ => b y),sum_add_distrib,d]
  omega

/-- Integer objective 10 vol(S) - 33 |S|, among supersets of T. -/
def Peak (g : V → V → Prop) (T S : Finset V) :=
  T ⊆ S ∧ ∀ A : Finset V, T ⊆ A →
    10 * volume g A + 33 * S.card ≤ 10 * volume g S + 33 * A.card

omit [DecidableEq V] in
theorem peak_exists [Fintype V] (g : V → V → Prop) (T : Finset V) :
    ∃ S, Peak g T S := by
  classical
  let P := (univ : Finset (Finset V)).filter (T ⊆ ·)
  let f (A : Finset V) : ℤ := 10 * (volume g A : ℤ) - 33 * (A.card : ℤ)
  obtain ⟨S,h,m⟩ := exists_max_image P f
    (show P.Nonempty from ⟨T,mem_filter.mpr ⟨mem_univ _,Subset.refl _⟩⟩)
  refine ⟨S,(mem_filter.mp h).2,?_⟩
  intro A u
  have w := m A (mem_filter.mpr ⟨mem_univ _,u⟩)
  unfold f at w
  omega

namespace Peak

theorem unique (s : Simple g) (b : Peak g T S) (o : u ∉ S)
    (a : x ∈ S) (c : y ∈ S) (p : g u x) (q : g u y) : x = y := by
  by_contra ne
  have h := b.2 (insert u S) (b.1.trans (subset_insert _ _))
  rw [volume_insert s o,card_insert_of_not_mem o] at h
  have := two_neighbours a c p q ne
  omega

def Border (g : V → V → Prop) (S : Finset V) (u : V) :=
  u ∉ S ∧ ∃ x ∈ S, g u x

theorem thin (s : Simple g) (b : Peak g T S) (p : Border g S x)
    (q : Border g S y) (r : Border g S z) (a : g x y) (c : g x z) : y = z := by
  by_contra yz
  obtain ⟨xo,u,hu,xu⟩ := p
  obtain ⟨yo,v,hv,yv⟩ := q
  obtain ⟨zo,w,hw,zw⟩ := r
  have dy : y ∉ insert x S := by simp [(sep s a).symm,yo]
  have dz : z ∉ insert y (insert x S) := by simp [Ne.symm yz,(sep s c).symm,zo]
  have up := b.2 (insert z (insert y (insert x S)))
    (b.1.trans ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))))
  rw [volume_insert s dz,volume_insert s dy,volume_insert s xo,
    card_insert_of_not_mem dz,card_insert_of_not_mem dy,card_insert_of_not_mem xo] at up
  have m := first_neighbour hu xu
  have n := two_neighbours (mem_insert_self x S) (mem_insert_of_mem hv)
    (s.2 _ _ a) yv (fun e => xo (e.symm ▸ hv))
  have k := two_neighbours (show x ∈ insert y (insert x S) by simp)
    (mem_insert_of_mem (mem_insert_of_mem hw)) (s.2 _ _ c) zw (fun e => xo (e.symm ▸ hw))
  omega

theorem lower (s : Simple g) (b : Peak g T S) (m : x ∈ S) (k : x ∉ T) :
    2 ≤ localDeg g S x := by
  have u := b.2 (S.erase x) (fun z p => mem_erase.mpr ⟨fun eq => k (eq ▸ p),b.1 p⟩)
  have v := volume_insert (g := g) (S := S.erase x) (x := x) s (by simp)
  rw [insert_erase m] at v
  rw [card_erase_of_mem m] at u
  have p : localDeg g (S.erase x) x ≤ localDeg g S x := by
    classical
    apply card_le_card
    intro z a
    exact mem_filter.mpr ((mem_filter.mp a).imp_left (fun h => (mem_erase.mp h).2))
  have t := card_pos.mpr (show S.Nonempty from ⟨_,m⟩)
  omega

end Peak
end Quartic
