import Quartic.SixPlain
namespace Quartic.Six
open Finset B1
variable {I : Type} {R : I → I → Prop}
theorem extendLists [Fintype I] (s : Simple R) 
    (P : I → Prop) (b : I → Fin 4) (F : I → Fin 4 → Prop)
    (good : ∀ i, P i → ¬F i (b i))
    (adj : ∀ i j, P i → P j → R i j → b i ≠ b j)
    (small : ∀ i, ¬P i → ∀ (N : Finset I) (B : Finset (Fin 4)),
      (∀ j ∈ N, R i j) → (∀ t ∈ B, F i t) → N.card + B.card ≤ 3) :
    ∃ h : I → Fin 4, (∀ i, P i → h i = b i) ∧ (∀ i, ¬F i (h i)) ∧
      ∀ ⦃i j⦄, R i j → h i ≠ h j := by
  classical
  let S := univ.filter P
  have build (L : Finset I) : ∃ h : I → Fin 4, (∀ i, P i → h i = b i) ∧
      (∀ i ∈ S ∪ L, ¬F i (h i)) ∧ ∀ i ∈ S ∪ L, ∀ j ∈ S ∪ L, R i j → h i ≠ h j := by
    induction L using Finset.induction_on with
    | empty =>
      simp only [union_empty,S,mem_filter,mem_univ,true_and]
      exact ⟨b,fun _ _ => rfl,good,fun i a j c => adj i j a c⟩
    | @insert i L _ ih =>
      obtain ⟨h,a,c,e⟩ := ih
      rw [union_insert]
      by_cases ni : i ∈ S ∪ L
      · rw [insert_eq_of_mem ni]; exact ⟨h,a,c,e⟩
      have np : ¬P i := fun t => ni (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩))
      let N := (S ∪ L).filter (R i)
      let B := univ.filter (F i)
      have bn : (N.image h).card ≤ N.card := card_image_le
      have bb : N.card + B.card ≤ 3 := small i np _ _
        (fun _ l => (mem_filter.mp l).2) (fun _ t => (mem_filter.mp t).2)
      obtain ⟨z,_,m⟩ := not_subset.mp (show ¬univ ⊆ N.image h ∪ B from by
        intro sub
        have w := (card_le_card sub).trans (card_union_le _ _)
        rw [card_univ,Fintype.card_fin] at w
        omega)
      have away {j} (p : j ∈ S ∪ L) (r : R i j) : z ≠ h j :=
        fun f => m (mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨p,r⟩,f.symm⟩))
      have ne {j} (p : j ∈ S ∪ L) : j ≠ i := fun l => ni (l ▸ p)
      refine ⟨fun j => if j = i then z else h j,fun j l => ?_,?_,?_⟩
      · simp only [if_neg (show j ≠ i from fun t => np (t ▸ l))]; exact a _ l
      · intro j p
        rcases mem_insert.mp p with rfl|p
        · simp only [if_pos rfl]; exact fun l => m (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩))
        simp only [if_neg (ne p)]; exact c j p
      intro j pj k pk r
      rcases mem_insert.mp pj with rfl|jj <;> rcases mem_insert.mp pk with rfl|kk
      · exact (s.1 _ r).elim
      · simpa only [if_pos rfl,if_neg (ne kk)] using away kk r
      · simpa only [if_pos rfl,if_neg (ne jj)] using (away jj (s.2 _ _ r)).symm
      simp only [if_neg (ne jj),if_neg (ne kk)]
      exact e _ jj _ kk r
  obtain ⟨h,a,c,e⟩ := build univ
  exact ⟨h,a,fun i => c i (mem_union_right _ (mem_univ _)),fun {_ _} => e _ (mem_union_right _ (mem_univ _)) _ (mem_union_right _ (mem_univ _))⟩


namespace Rows
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}

theorem marks [Fintype V] (r : Six.Rows g p) :
    ∃ f : V → Fin 4, ∀ ⦃a b⦄, g p a → g p b → f a = f b → a = b := by
  classical
  let A := univ.filter (g p)
  have c : Fintype.card ↥A ≤ 4 := by
    rw [Fintype.card_coe]; exact r.v.d p _ (fun _ t => (mem_filter.mp t).2)
  let F (a : ↥A) : Fin 4 := Fin.castLE c (Fintype.equivFin ↥A a)
  have inj : Function.Injective F := fun _ _ e => (Fintype.equivFin ↥A).injective
    (Fin.ext (congrArg (fun x : Fin 4 => x.val) e))
  refine ⟨fun x => if i : g p x then F ⟨x,mem_filter.mpr ⟨mem_univ _,i⟩⟩ else 0,?_⟩
  intro a b i j e
  simp only [dif_pos i,dif_pos j] at e
  exact congrArg Subtype.val (inj e)

theorem Weak.notFork (i : r.Weak x) (n : r.Fork y) : x ≠ y :=
  fun e => n.2 (e ▸ i.reg)

theorem twoWeak (f : r.Fork a) (i : r.Weak x) (j : r.Weak y) (k : r.Weak z)
    (m : x ≠ y) : z = x ∨ z = y := by
  classical
  by_contra n
  simp only [not_or] at n
  have l := r.v.d p {z,x,y,a,r.mateOf a} (by
    intro b w
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|w
    · exact k.1
    · exact i.1
    · exact j.1
    · exact f.adj
    exact w.symm ▸ f.other.adj)
  simp [n,m,k.notFork f,k.notFork f.other,i.notFork f,i.notFork f.other,j.notFork f,
    j.notFork f.other,f.mate.1] at l

variable [DecidableEq V] {X Y : UnitId V}

theorem Weak.noMix (i : r.Weak x) (w : r.Mixed X) : False := by
  obtain ⟨_,_,l,m,d⟩ := w
  exact noThird (r.forkDrop l.1) (r.forkDrop m.1) d i

def Ban (r : Six.Rows g p) (f : V → Fin 4) (X : UnitId V) (v : Fin 4) :=
  ¬r.Mixed X ∧ ∃ a, r.Faces X a ∧ (v = f a ∨ v = f (r.mateOf a))

theorem facesTwo (u : r.Faces X a) (v : r.Faces X b) (m : ¬r.Mixed X) :
    b = a ∨ b = r.mateOf a := by
  by_cases d : a = b
  · exact .inl d.symm
  exact .inr (u.1.eq d (Classical.byContradiction fun w => m ⟨a,b,u,v,w⟩)).symm

theorem banPair (f : V → Fin 4) (u : r.Faces X a) {v} (e : r.Ban f X v) :
    v = f a ∨ v = f (r.mateOf a) := by
  obtain ⟨m,b,w,h⟩ := e
  rcases facesTwo u w m with d|d
  · rwa [d] at h
  rw [d,u.1.back] at h
  exact h.symm

theorem slot [Fintype V] (r : Six.Rows g p) (f : V → Fin 4)
    (inj : ∀ ⦃i j⦄, g p i → g p j → f i = f j → i = j) (fa : r.Fork a) :
    ∃ h : UnitId V → Fin 4, (∀ ⦃X Y⦄, r.Adj X Y → h X ≠ h Y) ∧
      (∀ X, ¬r.Ban f X (h X)) ∧ (∀ ⦃x⦄, r.Weak x → h (r.U x) ≠ f x) ∧
      ∀ ⦃x y⦄, r.Weak x → r.Weak y → r.U x ≠ r.U y → h (r.U x) = f y := by
  classical
  let P (X) := ∃ x, r.Weak x ∧ r.U x = X
  have choose (X) : ∃ v : Fin 4, P X →
      ¬r.Ban f X v ∧ (∀ x, r.Weak x → r.U x = X → v ≠ f x) ∧
      (∀ y, r.Weak y → r.U y ≠ X → v = f y) := by
    by_cases e : P X
    · obtain ⟨i,wi,rfl⟩ := e
      by_cases d : ∃ j, r.Weak j ∧ r.U j ≠ r.U i
      · obtain ⟨j,wj,n⟩ := d
        refine ⟨f j,fun _ => ⟨?_,?_,?_⟩⟩
        · rintro ⟨_,z,l,b⟩
          rcases b with m|m
          · exact wj.notFork l.1 (inj wj.1 l.1.adj m)
          exact wj.notFork l.1.other (inj wj.1 l.1.other.adj m)
        · exact fun x k l m => n ((congrArg r.U (inj wj.1 k.1 m)).trans l)
        intro y k l
        rcases twoWeak fa wi wj k (ne_of_apply_ne r.U n.symm) with t|t
        · exact (l (congrArg r.U t)).elim
        rw [t]
      have no (y) (wy : r.Weak y) (n : r.U y ≠ r.U i) : False := d ⟨y,wy,n⟩
      by_cases b : ∃ z, r.Faces (r.U i) z
      · obtain ⟨z,w⟩ := b
        obtain ⟨t,u,v,k⟩ := (by decide : ∀ a b c : Fin 4, ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c)
          (f i) (f z) (f (r.mateOf z))
        refine ⟨t,fun _ => ⟨fun k' => (banPair f w k').elim v k,?_,fun y a m => (no y a m).elim⟩⟩
        intro x wx n
        rw [← w.sameWeak wi wx n.symm]; exact u
      exact ⟨f a,fun _ => ⟨fun ⟨_,z,w,_⟩ => b ⟨z,w⟩,fun _ k _ l =>
        k.notFork fa (inj k.1 fa.adj l.symm),fun y a m => (no y a m).elim⟩⟩
    exact ⟨0,fun k => (e k).elim⟩
  choose b m using choose
  obtain ⟨h,j,w,t⟩ := extendLists r.simple P b (r.Ban f) (fun i d => (m i d).1) (by
    intro X Y i j l
    obtain ⟨x,a,e⟩ := id i
    obtain ⟨y,d,k⟩ := id j
    have ne := sep r.simple l
    rw [(m _ i).2.2 _ d (k.trans_ne ne.symm),(m _ j).2.2 _ a (e.trans_ne ne)]
    exact fun u => ne (e.symm.trans ((congrArg r.U (inj d.1 a.1 u).symm).trans k))) (by
    intro X _ N B h b
    by_cases ex : B.Nonempty
    · obtain ⟨v,i⟩ := ex
      obtain ⟨_,z,k,_⟩ := b _ i
      have small : N.card ≤ 1 := card_le_one.mpr fun _ u _ v => k.degree (h _ u) (h _ v)
      have bound := card_le_card (show B ⊆ {f z,f (r.mateOf z)} from fun x l => by
        simpa only [mem_insert,mem_singleton] using banPair f k (b x l))
      have := bound.trans card_le_two
      omega
    rw [not_nonempty_iff_eq_empty.mp ex,card_empty]
    have := r.degree _ N h
    omega)
  refine ⟨h,t,w,?_,?_⟩
  · intro x k
    have d : P (r.U x) := ⟨_,k,rfl⟩
    rw [j _ d]; exact (m _ d).2.1 x k rfl
  intro x y k l n
  have d : P (r.U x) := ⟨_,k,rfl⟩
  rw [j _ d]; exact (m _ d).2.2 y l n.symm

end Rows
end Quartic.Six

