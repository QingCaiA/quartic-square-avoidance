import Quartic.Avoid
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {x y a b : V}

def Matching (F : Finset (Edge V)) :=
  ∀ e ∈ F, ∀ l ∈ F, e ≠ l → Disjoint e l

omit [Fintype V] [DecidableEq V] in
theorem hit_bound {F : Finset (Edge V)} (m : Matching F) (U : Finset V)
    (touch : ∀ e ∈ F, ∃ v ∈ U, v ∈ e) : F.card ≤ U.card := by
  classical
  have h (e : ↥F) := touch e.val e.property
  choose f k i using h
  let j (e : ↥F) : ↥U := ⟨f e,k e⟩
  have inj : Function.Injective j := by
    intro e l eq
    have w : f e = f l := congrArg Subtype.val eq
    apply Subtype.ext
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (m _ e.property _ l.property ne) (i e) (w.symm ▸ i l)
  simpa using Fintype.card_le_of_injective j inj

private theorem outside (f : Frame g) (s : Quad g x y a b) (lo : Small g b) :
    (rim g {a,b} \ rim g {x,y}).card ≤ 2 := by
  let U := ((nbr g a).erase b).erase y
  have le : U.card ≤ 2 := by
    have h := f.deg a (nbr g a) (fun _ i => adj.mp i)
    have m : y ∈ (nbr g a).erase b := mem_erase.mpr ⟨s.f,adj.mpr (f.sg.2 _ _ s.b)⟩
    unfold U
    rw [card_erase_of_mem m,card_erase_of_mem (adj.mpr s.c)]
    omega
  have sub : (rim g {a,b} \ rim g {x,y}) ⊆ U.image (fun z => ({a,z} : Edge V)) := by
    intro e he
    obtain ⟨i,k⟩ := mem_sdiff.mp he
    obtain ⟨live,ne,nd⟩ := rim_mem.mp i
    have miss : Disjoint ({x,y} : Edge V) e := by
      by_cases h : e = {x,y}
      · rw [h] at nd
        refine (nd (disjoint_left.mpr ?_)).elim
        intro z u v
        simp only [mem_insert,mem_singleton] at u v
        rcases u with rfl|rfl
        · exact v.elim s.e.symm (sep f.sg s.b).symm
        · exact v.elim (sep f.sg s.d) s.f.symm
      exact Classical.byContradiction fun v => k (rim_mem.mpr ⟨live,h,v⟩)
    have port {v} (u : v ∈ e) : ∃ w, g v w ∧ e = {v,w} := by
      obtain ⟨c,d,h,eq⟩ := live
      rw [eq,mem_insert,mem_singleton] at u
      rcases u with rfl|rfl
      · exact ⟨_,h,eq⟩
      exact ⟨_,f.sg.2 _ _ h,eq.trans (pair_comm _ _)⟩
    obtain ⟨t,u,v⟩ := not_disjoint_iff.mp nd
    rw [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · obtain ⟨w,h,rfl⟩ := port v
      have ny : w ≠ y := by
        rintro rfl
        exact disjoint_left.mp miss (show w ∈ ({x,w} : Edge V) by simp) (by simp)
      exact mem_image.mpr ⟨w,mem_erase.mpr ⟨ny,mem_erase.mpr
        ⟨fun e => ne (by rw [e]),adj.mpr h⟩⟩,rfl⟩
    obtain ⟨w,h,rfl⟩ := port v
    rcases lo s.d (f.sg.2 _ _ s.c) h s.e with rfl|rfl
    · exact (disjoint_left.mp miss (mem_insert_self _ _) (by simp)).elim
    exact (ne (pair_comm _ _)).elim
  exact (card_le_card sub).trans (card_image_le.trans le)

def Petal (g : V → V → Prop) (e t : Edge V) :=
  ∃ a b i j, e = {a,b} ∧ t = {i,j} ∧ Quad g i j a b ∧ Small g b

theorem petals (f : Frame g) {F : Finset (Edge V)} (m : Matching F) (xy : g x y)
    (cover : ∀ e ∈ F, e = {x,y} ∨ Petal g e {x,y}) :
    (F.biUnion (rim g)).card ≤ 12 := by
  let t : Edge V := {x,y}
  let A := F.erase t
  have spec (e) (h : e ∈ A) : Petal g e t :=
    (cover e (mem_of_mem_erase h)).resolve_left (mem_erase.mp h).1
  let U := (nbr g x).erase y ∪ (nbr g y).erase x
  have k : A.card ≤ 3 := by
    have sm : U.card ≤ 6 := by
      have hx := f.deg x (nbr g x) (fun _ i => adj.mp i)
      have hy := f.deg y (nbr g y) (fun _ i => adj.mp i)
      refine le_trans (card_union_le _ _) ?_
      rw [card_erase_of_mem (adj.mpr xy),card_erase_of_mem (adj.mpr (f.sg.2 _ _ xy))]
      omega
    have sub : A.biUnion id ⊆ U := by
      intro u hu
      obtain ⟨e,he,d⟩ := mem_biUnion.mp hu
      obtain ⟨a,b,i,j,rfl,eq,s,_⟩ := spec e he
      change u ∈ ({a,b} : Edge V) at d
      rw [mem_insert,mem_singleton] at d
      rcases pairs eq (sep f.sg xy) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases d with rfl|rfl
        · exact mem_union_right _ (mem_erase.mpr ⟨s.e.symm,adj.mpr s.b⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨s.f.symm,adj.mpr (f.sg.2 _ _ s.d)⟩)
      rcases d with rfl|rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨s.e.symm,adj.mpr s.b⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨s.f.symm,adj.mpr (f.sg.2 _ _ s.d)⟩)
    have sizes (e : Edge V) (h : e ∈ A) : (id e).card = 2 := by
      obtain ⟨a,b,_,_,rfl,_,s,_⟩ := spec e h
      exact card_pair (sep f.sg s.c)
    have ds : (↑A : Set (Edge V)).PairwiseDisjoint id :=
      fun _ h _ i => m _ (mem_of_mem_erase h) _ (mem_of_mem_erase i)
    have bound := (card_le_card sub).trans sm
    rw [card_biUnion ds,sum_const_nat sizes] at bound
    omega
  let more := fun e => rim g e \ rim g t
  have bound : (A.biUnion more).card ≤ A.card * 2 := by
    apply card_biUnion_le_card_mul
    intro e he
    obtain ⟨a,b,i,j,rfl,eq,s,l⟩ := spec e he
    unfold more
    rw [eq]
    exact outside f s l
  have sub : F.biUnion (rim g) ⊆ rim g t ∪ A.biUnion more := by
    intro l hl
    obtain ⟨e,he,k⟩ := mem_biUnion.mp hl
    by_cases w : l ∈ rim g t
    · exact mem_union_left _ w
    have n : e ≠ t := fun a => w (a ▸ k)
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_erase.mpr ⟨n,he⟩,mem_sdiff.mpr ⟨k,w⟩⟩)
  have sz : (rim g t).card ≤ 6 := rim_size f.sg f.deg ⟨x,y,xy,rfl⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

end Quartic
