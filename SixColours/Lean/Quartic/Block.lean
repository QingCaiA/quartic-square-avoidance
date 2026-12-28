import Quartic.Classification
namespace Quartic
open Finset

variable {V : Type} {g r : V → V → Prop} {a b : V} {U : Finset V}

def Block (a b : V) (U : Finset V) (x y : V) :=
  ((x = a ∨ x = b) ∧ y ∈ U) ∨ ((y = a ∨ y = b) ∧ x ∈ U)

structure Four (a b : V) (U : Finset V) : Prop where
  ne : a ≠ b
  left : a ∉ U
  right : b ∉ U
  card : U.card = 4

def Minimal (g : V → V → Prop) :=
  Simple g ∧ Forces g ∧ ∀ r : V → V → Prop, Simple r → Below r g →
    (∃ x y, g x y ∧ ¬r x y) → Avoidable r

theorem Four.sg (k : Four a b U) : Simple (Block a b U) := by
  have no (x) (h : x = a ∨ x = b) (i : x ∈ U) : False := by
    rcases h with rfl|rfl
    · exact k.left i
    exact k.right i
  exact ⟨fun x e => (Or.symm e).elim (fun i => no x i.1 i.2) (fun i => no x i.1 i.2),
    fun _ _ e => Or.symm e⟩

theorem Four.small (k : Four a b U) {x : V} (i : x ∈ U) : Small (Block a b U) x := by
  have only {y} (h : Block a b U x y) : y = a ∨ y = b := by
    rcases h with ⟨e,_⟩|⟨e,_⟩
    · exact (e.elim (fun h => k.left (h ▸ i)) (fun h => k.right (h ▸ i))).elim
    exact e
  intro y z w e f d ne
  have he := only e
  have hf := only f
  have hd := only d
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp_all only [not_true_eq_false,
    or_comm,ne_eq]

theorem Four.core (k : Four a b U) : CoreFree (Block a b U) := by
  intro x y z w s
  rcases s.a with ⟨_,i⟩|⟨_,i⟩
  · exact Or.inr (Or.inl (k.small i))
  exact Or.inl (k.small i)

theorem Four.forces (k : Four a b U) : Forces (Block a b U) := by
  intro C c p s
  have n := columns k.sg ⟨C,c,p,s⟩ k.ne U (fun _ i =>
    ⟨Or.inl ⟨Or.inl rfl,i⟩,Or.inl ⟨Or.inr rfl,i⟩⟩)
  rw [k.card] at n
  omega

theorem Four.degree (k : Four a b U) : Degree (Block a b U) 4 := by
  classical
  refine ⟨?_,a,U,fun _ i => Or.inl ⟨Or.inl rfl,i⟩,k.card⟩
  intro x T h
  by_cases i : x ∈ U
  · exact (small_iff.mp (k.small i) _ h).trans (by decide)
  rw [← k.card]
  exact card_le_card fun y hy => ((h y hy).resolve_right (fun m => i m.2)).2

theorem Four.tf (k : Four a b U) : TriangleFree (Block a b U) := by
  have xor {x y} (e : Block a b U x y) : x ∈ U ↔ y ∉ U := by
    have sep {t} (d : t = a ∨ t = b) : t ∉ U :=
      fun i => d.elim (fun h => k.left (h ▸ i)) (fun h => k.right (h ▸ i))
    rcases e with ⟨d,i⟩|⟨d,i⟩
    · exact iff_of_false (sep d) (not_not.mpr i)
    exact iff_of_true i (sep d)
  intro x y z e f d
  have u := xor e
  have v := xor f
  have w := xor d
  tauto

theorem Four.load (k : Four a b U) : Load (Block a b U) 3 := by
  classical
  intro x y S all
  by_cases sn : S.Nonempty
  · obtain ⟨d,m⟩ := sn
    have xy := (all _ m).a
    rcases xy with ⟨xx,i⟩|⟨yy,i⟩
    · have sub (p) (hp : p ∈ S) : p.2 ∈ U.erase y := by
        have t := all _ hp
        have nx : x ∉ U := fun j => xx.elim (fun z => k.left (z ▸ j)) (fun z => k.right (z ▸ j))
        exact mem_erase.mpr ⟨t.f.symm,(t.d.resolve_left (fun h => nx h.2)).2⟩
      have inj : Set.InjOn Prod.snd (↑S : Set (V × V)) := by
        intro p hp q hq e
        have s := all p hp
        have t := all q hq
        exact Prod.ext ((k.small i (k.sg.2 _ _ s.a) s.b t.b s.e).resolve_left t.e.symm).symm e
      exact (card_le_card_of_injOn Prod.snd sub inj).trans (by rw [card_erase_of_mem i,k.card])
    · have ny : y ∉ U := fun j => yy.elim (fun z => k.left (z ▸ j)) (fun z => k.right (z ▸ j))
      have sub (p) (hp : p ∈ S) : p.1 ∈ U.erase x := by
        have t := all _ hp
        exact mem_erase.mpr ⟨t.e.symm,(t.b.resolve_right (fun h => ny h.2)).2⟩
      have inj : Set.InjOn Prod.fst (↑S : Set (V × V)) := by
        intro p hp q hq e
        have s := all p hp
        have t := all q hq
        exact Prod.ext e ((k.small i s.a (k.sg.2 _ _ s.d)
          (k.sg.2 _ _ t.d) s.f).resolve_left t.f.symm).symm
      exact (card_le_card_of_injOn Prod.fst sub inj).trans (by rw [card_erase_of_mem i,k.card])
  rw [not_nonempty_iff_eq_empty.mp sn]
  simp

theorem four_iff (s : Simple g) :
    ¬NoFour g ↔ ∃ a b U, Four a b U ∧ Below (Block a b U) g := by
  classical
  constructor
  · intro n
    unfold NoFour at n
    push_neg at n
    obtain ⟨a,b,d,S,k,lt⟩ := n
    obtain ⟨T,hT,sz⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    have col (z) (i : z ∈ T) := k z (hT i)
    refine ⟨a,b,T,⟨d,fun i => s.1 _ (col _ i).1,fun i => s.1 _ (col _ i).2,sz⟩,?_⟩
    rintro x y (⟨e,i⟩|⟨e,i⟩)
    · rcases e with rfl|rfl
      · exact (col _ i).1
      exact (col _ i).2
    rcases e with rfl|rfl
    · exact s.2 _ _ (col _ i).1
    exact s.2 _ _ (col _ i).2
  rintro ⟨a,b,T,k,h⟩ m
  have l := m k.ne T (fun _ i =>
    ⟨h (Or.inl ⟨Or.inl rfl,i⟩),h (Or.inl ⟨Or.inr rfl,i⟩)⟩)
  rw [k.card] at l
  omega

theorem Four.minimal [Fintype V] (k : Four a b U) : Minimal (Block a b U) := by
  classical
  refine ⟨k.sg,k.forces,?_⟩
  rintro r s l ⟨x,y,e,n⟩
  have deg : AtMost r 4 := fun t S p => k.degree.1 t S (fun _ u => l (p _ u))
  have lo {v} (i : v ∈ U) : Small r v := fun {_ _ _} d h j =>
    k.small i (l d) (l h) (l j)
  have cf : CoreFree r := by
    intro i j w z q
    rcases l q.a with m|m
    · exact Or.inr (Or.inl (lo m.2))
    exact Or.inl (lo m.2)
  apply (classification s deg cf).1.mpr
  apply Classical.byContradiction
  intro h
  obtain ⟨c,d,T,u,v⟩ := (four_iff s).mp h
  have cs (t) (i : t ∈ T) : r c t := v (Or.inl ⟨Or.inl rfl,i⟩)
  have ds (t) (i : t ∈ T) : r d t := v (Or.inl ⟨Or.inr rfl,i⟩)
  have big {t} (q : ∀ z ∈ T, r t z) : t = a ∨ t = b := by
    by_cases i : t ∈ U
    · have sm := small_iff.mp (lo i) T q
      rw [u.card] at sm
      omega
    obtain ⟨z,iz⟩ := card_pos.mp (show 0 < T.card by rw [u.card]; decide)
    exact ((l (q z iz)).resolve_right (fun h => i h.2)).1
  have eq : T = U := by
    refine eq_of_subset_of_card_le ?_ (by rw [u.card,k.card])
    intro t i
    have nc : c ∉ U := fun j =>
      (big cs).elim (fun e => k.left (e ▸ j)) (fun e => k.right (e ▸ j))
    exact ((l (cs _ i)).resolve_right (fun e => nc e.2)).2
  have all {z t} (h : z = a ∨ z = b) (i : t ∈ U) : r z t := by
    have i' : t ∈ T := eq.symm ▸ i
    have m := big cs
    have j := big ds
    have ne := u.ne
    have zd : z = c ∨ z = d := by
      rcases m with rfl|rfl <;> rcases j with rfl|rfl <;> tauto
    exact zd.elim (fun w => w.symm ▸ cs t i') (fun w => w.symm ▸ ds t i')
  exact e.elim (fun j => n (all j.1 j.2)) (fun j => n (s.2 _ _ (all j.1 j.2)))

theorem sharp_load :
    ∃ g : Fin 6 → Fin 6 → Prop, Simple g ∧ Degree g 4 ∧ TriangleFree g ∧
      Load g 3 ∧ ¬ Load g 2 ∧ CoreFree g ∧ Minimal g := by
  have k : Four (0 : Fin 6) 1 {2,3,4,5} := by constructor <;> decide
  exact ⟨_,k.sg,k.degree,k.tf,k.load,fun h =>
    (neg_forces.mpr (triangle_free k.sg k.degree.1 k.tf h).possible) k.forces,k.core,k.minimal⟩

end Quartic
