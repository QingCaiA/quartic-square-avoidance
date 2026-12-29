import Quartic.SixParity

namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} (r : Six.Rows g p)

def Good (A : Finset V) (k : V → Fin 3) :=
  (∀ ⦃a b⦄, a ∈ A → b ∈ A → k a = k b → a = b) ∧
  (∀ ⦃x y⦄, r.Reg x → r.C x = A → r.Outer x y → k y = 2) ∧
  (∀ ⦃x y⦄, r.Reg x → r.C x = A → r.C y = r.D x → r.Center y → k y = 1)

theorem signs (x : V) (rX : r.Reg x) : ∃ k, r.Good (r.C x) k := by
  classical
  by_cases h : ∃ y, r.Outer x y
  · obtain ⟨y,p⟩ := h
    obtain ⟨a,i,b,j,n,ay,by',ta,tb⟩ := r.outer_two rX p
    have ab : r.C a = r.C b := ta.trans tb.symm
    have whole : r.C x = {a,b,y} :=
      (eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr p.1)))
        (by rw [r.size (r.regLive rX),card_eq_three.mpr ⟨_,_,_,n,ay,by',rfl⟩])).symm
    have list : ∀ t ∈ r.C x, t = a ∨ t = b ∨ t = y := by
      intro t l
      simpa only [whole,mem_insert,mem_singleton] using l
    let k : V → Fin 3 := fun t =>
      if t = y then 2 else if (t = a ↔ r.Center a) then 1 else 0
    refine ⟨k,?_,?_,?_⟩
    · intro u w ui wi
      rcases list _ ui with e|e|e <;> rcases list _ wi with f|f|f <;> subst u <;> subst w <;>
        by_cases ca : r.Center a <;> simp [k,ca,ay,by',n,n.symm]
    · intro u w _ d f
      have := r.outer_unique rX (r.outer_change f d) p
      simp [k,this]
    intro u w _ d f c
    have eq := f.trans (r.sameD d)
    have out : w ≠ y := fun e => p.2 (e ▸ eq)
    rcases list _ (r.opp rX eq).2.1 with e|e|e
    · subst w
      simp [k,ay,c]
    · subst w
      have no : ¬r.Center a := fun u => n (r.regUnique (r.regOf (r.opp rX ta).1 (r.opp rX ta).2.2.symm) ab u c)
      simp [k,by',n.symm,no]
    exact (out e).elim
  obtain ⟨a,i,b,j,c,l,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (r.C x).card by rw [r.size (r.regLive rX)]; decide)
  have whole : r.C x = {a,b,c} :=
    (eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr l)))
      (by rw [r.size (r.regLive rX),card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩])).symm
  have list : ∀ t ∈ r.C x, t = a ∨ t = b ∨ t = c := by
    intro t m
    simpa only [whole,mem_insert,mem_singleton] using m
  let k : V → Fin 3 := fun t => if t = a then 0 else if t = b then 1 else 2
  refine ⟨k,?_,fun _ _ _ e p => (h ⟨_,r.outer_change p e⟩).elim,?_⟩
  · intro u w ui wi
    rcases list _ ui with e|e|e <;> rcases list _ wi with f|f|f <;> subst u <;> subst w <;>
      simp [k,ab.symm,ac.symm,bc.symm,ab,ac,bc]
  intro u w _ d f t
  have eq := f.trans (r.sameD d)
  have p' := r.opp rX eq
  obtain ⟨z,m,_⟩ := t
  exact (h (r.extOpp (r.regOf p'.1 p'.2.2.symm) m p'.2.2.symm)).elim

theorem consistent : ∃ K : Finset V → V → Fin 3, ∀ x, r.Reg x → r.Good (r.C x) (K (r.C x)) := by
  classical
  have h (A : Finset V) : ∃ k, (∃ x, r.Reg x ∧ r.C x = A) → r.Good A k := by
    by_cases e : ∃ x, r.Reg x ∧ r.C x = A
    · obtain ⟨x,m,rfl⟩ := e
      obtain ⟨k,h⟩ := r.signs x m
      exact ⟨k,fun _ => h⟩
    exact ⟨fun _ => 0,fun i => (e i).elim⟩
  choose K spec using h
  exact ⟨K,fun x n => spec _ ⟨_,n,rfl⟩⟩

structure Labels (k : V → Fin 3) (t : V → V → Fin 3) : Prop where
  row : ∀ ⦃x y⦄, r.Reg x → r.C x = r.C y → x ≠ y → k x ≠ k y
  col : ∀ ⦃x y z⦄, r.Reg x → y ∈ r.C x → z ∈ r.C x → t x y = t x z → y = z
  sync : ∀ ⦃x y⦄, r.C x = r.C y → t x = t y
  over : ∀ ⦃x y⦄, r.Reg x → r.Outer x y → t x y = 2
  own : ∀ ⦃x y⦄, r.Reg x → r.C y = r.D x → t x y = k y
  pin : ∀ ⦃x⦄, r.Reg x → r.Center x → k x = 1


theorem labels : ∃ k t, r.Labels k t := by
  obtain ⟨K,h⟩ := r.consistent
  refine ⟨fun x => K (r.D x) x,fun x => K (r.C x),?_,fun {x _ _} n i j => (h x n).1 i j,
    fun {_ _} e => congrArg K e,fun {x _} n => (h x n).2.1 n rfl,?_,?_⟩
  · intro x y n e d eq
    obtain ⟨a,i⟩ := r.side n
    have l := r.opp n i
    have j := r.opp (r.regSame n e) (i.trans (r.sameD e))
    rw [← i,← r.sameD e,← i] at eq
    exact d ((h a (r.regOf l.1 l.2.2.symm)).1 l.1 j.1 eq)
  · intro x y n e
    rw [(r.opp n e).2.2]
  intro x n i
  obtain ⟨a,m⟩ := r.side n
  have t := r.opp n m
  have k := r.regOf t.1 t.2.2.symm
  rw [← m]
  exact (h a k).2.2 k rfl t.2.2.symm i

theorem Labels.small {r : Six.Rows g p} {k t} (l : r.Labels k t)
    (n : r.Reg x) (i : r.Outer x y) : k x = 0 ∨ k x = 1 := by
  obtain ⟨a,e⟩ := r.side n
  have q := r.opp n e
  have reg := r.regOf q.1 q.2.2.symm
  obtain ⟨b,o⟩ := r.extOpp n i e
  have a2 : k x ≠ 2 := by
    rw [← l.own reg q.2.2.symm,← l.over reg o]
    intro d
    exact o.2 ((l.col reg q.1 o.1 d) ▸ q.2.2.symm)
  omega

theorem Labels.tip {r : Six.Rows g p} {k t} (l : r.Labels k t)
    (n : r.Reg x) (i : r.Outer x y) (np : y ≠ p) (m : x ∉ r.C y) : k x = 0 := by
  obtain ⟨a,e,j⟩ := r.outerPin i np
  have d : x ≠ a := fun w => m (w.symm ▸ j.2)
  exact (l.small n i).resolve_right fun h =>
    l.row n e.symm d (h.trans (l.pin (r.regSame n e.symm) j.center).symm)

variable [DecidableEq V]

noncomputable def U (x : V) : UnitId V := {r.C x,r.D x}

theorem sameU (h : r.C x = r.C y) : r.U x = r.U y := by
  rw [U,U,h,r.sameD h]

theorem oppU (n : r.Reg x) (e : r.C y = r.D x) : r.U x = r.U y := by
  rw [U,U,(r.opp n e).2.2,e,pair_comm]

theorem inU (h : r.U x = r.U y) : r.C x = r.C y ∨ r.C x = r.D y := by
  have m : r.C x ∈ r.U y := by rw [← h]; exact mem_insert_self _ _
  simpa only [U,mem_insert,mem_singleton] using m

theorem different (i : r.Outer x y) : r.U x ≠ r.U y :=
  fun e => (r.inU e.symm).elim (r.other i.1) i.2

theorem regU (n : r.Reg x) (e : r.U x = r.U y) : r.Reg y := by
  rcases r.inU e.symm with l|l
  · exact r.regSame n l.symm
  exact r.regOf (r.opp n l).1 (r.opp n l).2.2.symm

def Adj (X Y : UnitId V) := ∃ x y, r.Reg x ∧ r.Reg y ∧ r.Outer x y ∧ r.U x = X ∧ r.U y = Y

theorem link (n : r.Reg x) (m : r.Reg y) (i : r.Outer x y) : r.Adj (r.U x) (r.U y) :=
  ⟨x,y,n,m,i,rfl,rfl⟩

theorem simple : Simple r.Adj := by
  constructor
  · rintro _ ⟨x,y,_,_,i,e,f⟩
    exact r.different i (e.trans f.symm)
  rintro _ _ ⟨x,y,n,m,i,rfl,rfl⟩
  obtain ⟨z,k,a⟩ := r.turn i (r.regLive m)
  exact ⟨_,_,m,r.regSame n a.symm,k,rfl,r.sameU a⟩

theorem degree : AtMost r.Adj 2 := by
  classical
  intro X S h
  have owner (Y) (j : Y ∈ S) : ∃ C ∈ X, ∃ x y, r.Reg x ∧ r.Outer x y ∧ r.C x = C ∧ r.U y = Y := by
    obtain ⟨x,y,n,_,i,l,m⟩ := h _ j
    exact ⟨_,l ▸ (mem_insert_self (r.C x) {r.D x}),_,_,n,i,rfl,m⟩
  by_cases n : S.Nonempty
  · obtain ⟨Y,hY⟩ := n
    obtain ⟨u,w,_,_,_,l,_⟩ := h Y hY
    choose! f pin use using owner
    have inj : Set.InjOn f ↑S := by
      intro A i B j eq
      obtain ⟨x,a,_,m,d,e⟩ := use A i
      obtain ⟨y,b,t,k,l',p'⟩ := use B j
      have v := r.outer_unique t (r.outer_change m (d.trans (eq.trans l'.symm))) k
      exact e.symm.trans ((congrArg r.U v).trans p')
    have sz : X.card ≤ 2 := by rw [← l]; exact card_le_two
    exact (card_le_card_of_injOn f (fun Y j => pin Y j) inj).trans sz
  rw [not_nonempty_iff_eq_empty.mp n]
  simp

end Quartic.Six.Rows

