import Quartic.ChargeNine
namespace Quartic.Core
open Finset Fan

variable {V I : Type} {g : V → V → Prop} {t : V → V → I}

def Meets (g : V → V → Prop) (t : V → V → I) (u v : I) : Prop :=
  ∃ x y z, g x y ∧ g x z ∧ y ≠ z ∧ t x y = u ∧ t x z = v

theorem flip {u v} (h : Meets g t u v) : Meets g t v u := by
  obtain ⟨x,y,z,e,f,k,m,n⟩ := h
  exact ⟨x,z,y,f,e,k.symm,n,m⟩

theorem notSelf (p : Proper g t) {u} (h : Meets g t u u) : False := by
  obtain ⟨_,_,_,e,f,k,m,n⟩ := h
  exact k (p.inj e f (m.trans n.symm))

noncomputable def seen (g : V → V → Prop) (t : V → V → I) (s : Finset I) (u : I) : Finset I := by
  classical
  exact s.filter (Meets g t u)

theorem seen_mem {v u : I} {s : Finset I} : v ∈ seen g t s u ↔ v ∈ s ∧ Meets g t u v := by
  classical simp [seen]

def ShortSupport (g : V → V → Prop) (t : V → V → I) (u : I) : Prop :=
  ∃ a b, ∀ ⦃x y⦄, g x y → t x y = u → x = a ∨ x = b

variable [Fintype V]

theorem few (d : AtMost g 4) {s : Finset I} {u : I} (h : ShortSupport g t u) :
    (seen g t s u).card ≤ 8 := by
  classical
  obtain ⟨a,b,two⟩ := h
  let B x := (nb g x).image (t x)
  have sub : seen g t s u ⊆ B a ∪ B b := by
    intro v m
    obtain ⟨x,y,z,e,f,_,l,r⟩ := (seen_mem.mp m).2
    have z' : v ∈ B x := mem_image.mpr ⟨z,nb_mem.mpr f,r⟩
    rcases two e l with rfl|rfl
    · exact mem_union_left _ z'
    exact mem_union_right _ z'
  have small x : (B x).card ≤ 4 := card_image_le.trans (nb_le d x)
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (small a) (small b)))
  omega

def Accounted (g : V → V → Prop) (t : V → V → I) : Prop :=
  ∀ s : Finset I, s.Nonempty → (∀ u ∈ s, ¬ShortSupport g t u) →
    Nonempty (Ledger V s.card (∑ u ∈ s, (seen g t s u).card))

theorem remove (d : AtMost g 4) (h : Accounted g t) (s : Finset I) (m : s.Nonempty) :
    ∃ u ∈ s, (seen g t s u).card ≤ 8 := by
  classical
  by_contra! bad
  obtain ⟨book⟩ := h s m (fun u hu a => (Nat.not_le_of_lt (bad u hu)) (few d a))
  have many : (∑ _u ∈ s, 9) ≤ ∑ u ∈ s, (seen g t s u).card :=
    sum_le_sum fun u hu => bad u hu
  rw [sum_const] at many
  have left : s.card • (9 : ℕ) = s.card * 9 := by
    generalize s.card = n
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,ih,Nat.succ_mul]
  rw [left] at many
  have := book.average
  have := card_pos.mpr m
  omega

theorem greedy (d : AtMost g 4) (h : Accounted g t) (p : Proper g t) (s : Finset I) :
    ∃ f : I → Fin 9, ∀ u ∈ s, ∀ v ∈ s, Meets g t u v → f u ≠ f v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases m : s.Nonempty
    · obtain ⟨a,ha,small⟩ := remove d h s m
      obtain ⟨f,gf⟩ := ih _ (erase_ssubset ha)
      obtain ⟨c,hc⟩ : ∃ c, c ∉ (seen g t s a).image f := by
        by_contra! bad
        have le := card_le_card (show univ ⊆ (seen g t s a).image f from fun u _ => bad u)
        rw [card_univ,Fintype.card_fin] at le
        exact (Nat.not_le_of_lt (show 8 < 9 by decide)) (le.trans (card_image_le.trans small))
      refine ⟨fun v => if v = a then c else f v,?_⟩
      intro u hu v hv e
      change (if u = a then c else f u) ≠ (if v = a then c else f v)
      by_cases i : u = a <;> by_cases j : v = a
      · subst u v;exact (notSelf p e).elim
      · subst u;rw [if_pos rfl,if_neg j]
        exact fun eq => hc (mem_image.mpr ⟨v,seen_mem.mpr ⟨hv,e⟩,eq.symm⟩)
      · subst v;rw [if_neg i,if_pos rfl]
        exact fun eq => hc (mem_image.mpr ⟨u,seen_mem.mpr ⟨hu,flip e⟩,eq⟩)
      rw [if_neg i,if_neg j]
      exact gf u (mem_erase.mpr ⟨i,hu⟩) v (mem_erase.mpr ⟨j,hv⟩) e
    exact ⟨fun _ => 0,fun u hu => (m ⟨u,hu⟩).elim⟩

def Routed (g : V → V → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : V → V → I), Proper g t ∧ Safe g t ∧ Accounted g t

theorem compress (d : AtMost g 4) (h : Routed g) : Free g 9 := by
  obtain ⟨I,fin,t,p,w,a⟩ := h
  letI : Fintype I := fin
  obtain ⟨f,good⟩ := greedy d a p univ
  refine ⟨fun u v => f (t u v),⟨fun e => congrArg f (p.sym e),?_⟩,?_⟩
  · intro x y z e b eq
    by_contra ne
    exact good _ (mem_univ _) _ (mem_univ _) ⟨x,y,z,e,b,ne,rfl,rfl⟩ eq
  intro x y z r e b k l i j
  exact (w e b k l i j).imp (congrArg f) (congrArg f)

/-- Two remaining geometric inputs: finite coverage and the existence
of a terminal routing with its incidence ledgers. -/
theorem main9 (s : Simple g) (d : AtMost g 4) (u : Unique g) (tested : Atlas g)
    (low : ∀ r, Simple r → Sub r g → (∀ a b, ¬Large r a b) → Avoidable r → Routed r)
    (av : Avoidable g) : Free g 9 := by
  apply finish9 s u tested _ av
  intro r sr rg no ok
  exact compress (fun v S a => d v S fun i m => rg (a i m)) (low r sr rg no ok)

end Quartic.Core
