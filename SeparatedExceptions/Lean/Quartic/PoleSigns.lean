import Quartic.PoleUnits

namespace Quartic.B1
open Finset
variable {V : Type} {g : V → V → Prop} {x y z a b c : V}

namespace Blocks
variable (r : Blocks g)

/-- Label the three common columns. The external column has index 2,
and an internal center has index 1. -/
def Good (A : Finset V) (k : V → Fin 3) :=
  (∀ ⦃a b⦄, a ∈ A → b ∈ A → k a = k b → a = b) ∧
  (∀ ⦃x y⦄, r.C x = A → r.Outer x y → k y = 2) ∧
  (∀ ⦃x y⦄, r.C x = A → r.C y = r.D x → r.Center y → k y = 1)

theorem signs (x : V) : ∃ k, r.Good (r.C x) k := by
  classical
  by_cases h : ∃ y, r.Outer x y
  · obtain ⟨y,p⟩ := h
    obtain ⟨a,i,b,j,n,ay,by',ta,tb⟩ := r.outer_two p
    have ab : r.C a = r.C b := ta.trans tb.symm
    have whole : r.C x = {a,b,y} :=
      (eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr p.1)))
        (by rw [r.size,card_eq_three.mpr ⟨_,_,_,n,ay,by',rfl⟩])).symm
    have list : ∀ t ∈ r.C x, t = a ∨ t = b ∨ t = y := by
      intro t l
      simpa only [whole,mem_insert,mem_singleton] using l
    let k : V → Fin 3 := fun t =>
      if t = y then 2 else if (t = a ↔ r.Center a) then 1 else 0
    refine ⟨k,?_,?_,?_⟩
    · intro u w ui wi
      rcases list _ ui with e|e|e <;> rcases list _ wi with f|f|f <;> subst u <;> subst w <;>
        by_cases ca : r.Center a <;> simp [k,ca,ay,by',n,n.symm]
    · intro u w d f
      have := r.outer_unique (r.outer_change f d) p
      simp [k,this]
    intro u w d f c
    have eq := f.trans (r.sameD d)
    have out : w ≠ y := fun e => p.2 (e ▸ eq)
    rcases list _ (r.opposite eq).2.1 with e|e|e
    · subst w
      simp [k,ay,c]
    · subst w
      have no : ¬r.Center a := fun u => n (r.unique_center ab u c)
      simp [k,by',n.symm,no]
    exact (out e).elim
  obtain ⟨a,i,b,j,c,l,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (r.C x).card by rw [r.size]; decide)
  have whole : r.C x = {a,b,c} :=
    (eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr l)))
      (by rw [r.size,card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩])).symm
  have list : ∀ t ∈ r.C x, t = a ∨ t = b ∨ t = c := by
    intro t m
    simpa only [whole,mem_insert,mem_singleton] using m
  let k : V → Fin 3 := fun t => if t = a then 0 else if t = b then 1 else 2
  refine ⟨k,?_,fun _ _ e p => (h ⟨_,r.outer_change p e⟩).elim,?_⟩
  · intro u w ui wi
    rcases list _ ui with e|e|e <;> rcases list _ wi with f|f|f <;> subst u <;> subst w <;>
      simp [k,ab.symm,ac.symm,bc.symm,ab,ac,bc]
  intro u w d f t
  exact (r.full h (r.opposite (f.trans (r.sameD d))).2.1 t).elim

theorem consistent : ∃ K : Finset V → V → Fin 3, ∀ x, r.Good (r.C x) (K (r.C x)) := by
  classical
  have h (A : Finset V) : ∃ k, (∃ x, r.C x = A) → r.Good A k := by
    by_cases e : ∃ x, r.C x = A
    · obtain ⟨x,rfl⟩ := e
      obtain ⟨k,h⟩ := r.signs x
      exact ⟨k,fun _ => h⟩
    exact ⟨fun _ => 0,fun i => (e i).elim⟩
  choose K spec using h
  exact ⟨K,fun x => spec _ ⟨_,rfl⟩⟩

structure Labels (k : V → Fin 3) (t : V → V → Fin 3) : Prop where
  row : ∀ ⦃x y⦄, r.C x = r.C y → x ≠ y → k x ≠ k y
  col : ∀ ⦃x y z⦄, y ∈ r.C x → z ∈ r.C x → t x y = t x z → y = z
  sync : ∀ ⦃x y⦄, r.C x = r.C y → t x = t y
  over : ∀ ⦃x y⦄, r.Outer x y → t x y = 2
  own : ∀ ⦃x y⦄, r.C y = r.D x → t x y = k y
  pin : ∀ ⦃x⦄, r.Center x → k x = 1

theorem Labels.tip {r : Blocks g} {k t} (l : r.Labels k t) (m : r.Outer x y)
    (out : x ∉ r.C y) : k x = 0 := by
  obtain ⟨w,i,e⟩ := r.turn m
  have pin := r.receives i
  have a1 : k x ≠ 1 := by
    rw [← l.pin pin]
    exact l.row e.symm (fun n => out (n.symm ▸ i.1))
  obtain ⟨a,_,_,_,_,f,_⟩ := r.pair x
  have g1 := (r.opposite f).1
  have g2 := (r.opposite (f.trans (r.sameD e.symm))).1
  have ext : ∃ b, r.Outer a b := Classical.byContradiction fun b => r.full b g2 pin
  obtain ⟨b,h⟩ := ext
  have a2 : k x ≠ 2 := by
    rw [← l.own (r.opposite f).2.2.symm,← l.over h]
    intro d
    exact h.2 ((l.col g1 h.1 d) ▸ (r.opposite f).2.2.symm)
  omega

theorem label_exists : ∃ k t, r.Labels k t := by
  obtain ⟨K,h⟩ := r.consistent
  refine ⟨fun x => K (r.D x) x,fun x => K (r.C x),?_,fun {x _ _} i j => (h x).1 i j,
    fun {_ _} e => congrArg K e,fun {x _} i => (h x).2.1 rfl i,?_,?_⟩
  · intro x y e n eq
    obtain ⟨a,_,_,_,_,i,_⟩ := r.pair x
    rw [← i,← r.sameD e,← i] at eq
    exact n ((h a).1 (r.opposite i).1 (r.opposite (i.trans (r.sameD e))).1 eq)
  · intro x y e
    rw [(r.opposite e).2.2]
  intro x i
  obtain ⟨a,_,_,_,_,m,_⟩ := r.pair x
  rw [← m]
  exact (h a).2.2 rfl (r.opposite m).2.2.symm i

end Blocks
end Quartic.B1
