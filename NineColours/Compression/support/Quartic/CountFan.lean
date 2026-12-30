import Quartic.DeleteFan
namespace Quartic.Fan
open Finset
variable {V : Type} {g : V → V → Prop} {x i j k p r a b z u v t : V} {q : ℕ}

theorem hub (s : Simple g) (nt : Unique g)
    (tri : ∀ ⦃i j⦄, g x i → g x j → ¬g i j) : Hub g x := by
  refine ⟨s,tri,?_,?_⟩
  · intro i j p r y w o ip jp px ir jr rx
    exact nt o (s.2 _ _ y) (s.2 _ _ w) ip jp ir jr px.symm rx.symm
  intro p i j k pn gi ip gj jp gk kp ij ik
  exact nt pn.symm gi (s.2 _ _ ip) gj (s.2 _ _ jp) gk (s.2 _ _ kp) ij ik

variable [Fintype V]

noncomputable def nb (g : V → V → Prop) (x : V) : Finset V := by
  classical
  exact univ.filter (g x)

theorem nb_mem : i ∈ nb g x ↔ g x i := by classical simp [nb]
theorem nb_le (d : AtMost g 4) (x : V) : (nb g x).card ≤ 4 :=
  d x _ fun _ e => nb_mem.mp e

/-- On no-triple graphs each square contributes the two orders of its corner. -/
noncomputable def angles (g : V → V → Prop) (x : V) : Finset (V × V) := by
  classical
  exact univ.filter fun ij => ∃ p, Wing g x ij.1 ij.2 p

theorem angle : (i,j) ∈ angles g x ↔ ∃ p, Wing g x i j p := by classical simp [angles]

noncomputable def along (g : V → V → Prop) (x i : V) : Finset V := by
  classical
  exact univ.filter fun j => (i,j) ∈ angles g x

theorem along_mem : j ∈ along g x i ↔ ∃ p, Wing g x i j p := by
  classical simp [along,angle]

def Limit (g : V → V → Prop) :=
  ∀ x i, g x i → 3 ≤ (along g x i).card → (angles g x).card + (angles g i).card ≤ 20

theorem saturated (deg : AtMost g 4) (six : (angles g x).card = 12) :
    (nb g x).card = 4 ∧ ∀ ⦃i j⦄, g x i → g x j → i ≠ j → ∃ p, Wing g x i j p := by
  classical
  let S := nb g x
  let D := S.image fun a => (a,a)
  have sub : D ⊆ S ×ˢ S := by
    intro a m
    obtain ⟨u,y,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨y,y⟩
  have n : D.card = S.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have f : angles g x ⊆ (S ×ˢ S) \ D := by
    rintro ⟨a,b⟩ h
    obtain ⟨_,w⟩ := angle.mp h
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨nb_mem.mpr w.left,nb_mem.mpr w.right⟩,?_⟩
    intro v
    obtain ⟨k,_,e⟩ := mem_image.mp v
    exact w.ne ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
  have z : ((S ×ˢ S) \ D).card = S.card*S.card - S.card := by
    rw [card_sdiff sub,card_product,n]
  have size : S.card = 4 := by
    have u' := card_le_card f
    rw [six,z] at u'
    have := nb_le deg x
    change S.card ≤ 4 at this
    have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases this with h|h|h|h|h <;> rw [h] at u' <;> omega
  refine ⟨size,fun i j gi gj ij => angle.mp ?_⟩
  rw [eq_of_subset_of_card_le f (by rw [six,z,size])]
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨nb_mem.mpr gi,nb_mem.mpr gj⟩,?_⟩
  intro m
  obtain ⟨_,_,k⟩ := mem_image.mp m
  exact ij ((congrArg Prod.fst k).symm.trans (congrArg Prod.snd k))

theorem spokes (s : Simple g) (deg : AtMost g 4) (nt : Unique g)
    (six : (angles g x).card = 12) (gx : g x i) :
    3 ≤ (along g x i).card ∧ (nb g i).card = 4 ∧
    ∀ p, dropAt g x i p → ∃ j, g x j ∧ i ≠ j ∧ g j p := by
  classical
  let S := (nb g x).erase i
  let T := (nb g i).erase x
  obtain ⟨n,f⟩ := saturated deg six
  have size : S.card = 3 := by unfold S; rw [card_erase_of_mem (nb_mem.mpr gx),n]
  have cover : ∀ j ∈ S, ∃ p, Wing g x i j p :=
    fun _ m => f gx (nb_mem.mp (mem_of_mem_erase m)) (mem_erase.mp m).1.symm
  haveI : Nonempty V := ⟨x⟩
  choose! b good using cover
  have inj : Set.InjOn b (↑S) := by
    intro j m k a e
    have u := good j m
    have v := good k a
    rw [←e] at v
    exact nt u.out.symm u.left (s.2 _ _ u.first) u.right (s.2 _ _ u.second)
      v.right (s.2 _ _ v.second) u.ne v.ne
  have sub : S.image b ⊆ T := by
    intro a h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨(good _ m).out,nb_mem.mpr (good _ m).first⟩
  have cs : (S.image b).card = 3 := (card_image_of_injOn inj).trans size
  have ct : T.card = (nb g i).card - 1 := card_erase_of_mem (nb_mem.mpr (s.2 _ _ gx))
  have n' := card_le_card sub
  have := nb_le deg i
  refine ⟨size ▸ card_le_card (show S ⊆ along g x i from fun j m => along_mem.mpr ⟨_,good j m⟩),by omega,?_⟩
  intro p d
  have m : p ∈ T := mem_erase.mpr ⟨d.2.2,nb_mem.mpr d.1⟩
  rw [← eq_of_subset_of_card_le sub (by omega)] at m
  obtain ⟨j,h,rfl⟩ := mem_image.mp m
  exact ⟨j,(good j h).right,(good j h).ne,(good j h).second⟩

end Quartic.Fan
