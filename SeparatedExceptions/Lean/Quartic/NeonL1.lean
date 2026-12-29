import Quartic.NeonSwitch
namespace Quartic.Neon
open Finset B1 B1.Blocks B1.Blocks.Scheme
variable {I : Type} {R : I → I → Prop} {a b i j z : I}

theorem twoOnly (d : AtMost R 2) (n : i ≠ j) (u : R a i) (v : R a j) (h : R a b) :
    b = i ∨ b = j := by
  classical
  by_contra k
  have l := d a {b,i,j} (by
    intro x m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption)
  rw [card_insert_of_not_mem (by simpa using k),card_pair n] at l
  omega

theorem twinEdge (d : AtMost R 2) (t : Twins R a b) (e : R a z) : R b z := by
  obtain ⟨i,j,n,u,v,h,k⟩ := t
  rcases twoOnly d n u v e with rfl|rfl <;> assumption

section
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {r : Blocks g} {k : V → Fin 3} {t : V → V → Fin 3}
  {p : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}
  {x y w v : V} {X Y : UnitId V}

theorem outgoing (pair : Twins r.Adj (r.U x) Y) : ∃ y, r.Outer x y := by
  obtain ⟨A,B,ne,⟨a,b,o,ea,eb⟩,⟨c,d,h,ec,ed⟩,_⟩ := pair
  rcases r.inU ea with i|i
  · exact ⟨_,r.outer_change o i⟩
  rcases r.inU ec with j|j
  · exact ⟨_,r.outer_change h j⟩
  exact (ne (eb.symm.trans ((congrArg r.U (r.outer_unique (r.outer_change o (i.trans j.symm)) h)).trans ed))).elim

theorem tipClear (s : r.Scheme k t p q) (same : r.C v = r.C x)
    (cap : Cap g x 3) (o : r.Outer v w) (i : g v y) (gap : r.Blank v y) : False := by
  have e := r.outer_change o same
  have out : x ∉ r.C w := by
    intro m
    obtain ⟨a,l,j,_⟩ := r.occupied (show r.Center x from ⟨w,e,m⟩)
    exact j (atCap r cap l)
  have out' : v ∉ r.C w := fun m => r.empty_end i gap ⟨w,o,m⟩
  have ve : v ≠ x := fun l => gap.1 (atCap r (l.symm ▸ cap) i)
  exact s.lab.row same ve ((s.lab.tip o out').trans (s.lab.tip e out).symm)

theorem twinSpare (s : r.Scheme k t p q) (pair : Twins r.Adj (r.U x) Y)
    (ne : r.U x ≠ Y) (same : r.U x = r.U y) (diff : r.C x ≠ r.C y)
    (cx : Cap g x 3) (cy : Cap g y 3) :
    ∃ u, ∀ v, r.U v = r.U x → ∀ w, g v w → ink r k t p q v w ≠ high u := by
  have pick : ∀ a b : Fin 3, ∃ u, a ≠ u ∧ b ≠ u := by decide
  obtain ⟨u,l,m⟩ := pick (p (r.U x)) (q (r.U x) Y)
  refine ⟨u,?_⟩
  intro v eq w e
  by_cases i : w ∈ r.C v
  · rw [common q i,eq]
    exact dye_diff _ _ l _ _
  by_cases j : v ∈ r.C w
  · have o := r.asymm j i
    have a : r.Adj (r.U x) (r.U w) := eq ▸ r.simple.2 _ _ (r.local_edge o)
    have b := twinEdge r.degree pair a
    rw [s.sym,common q j,s.sw.via ne a b] at *
    exact dye_diff _ _ m _ _
  obtain ⟨z,o⟩ := outgoing (show Twins r.Adj (r.U v) Y by rw [eq]; exact pair)
  rcases r.inU eq with f|f
  · exact (tipClear s f cx o e ⟨i,j⟩).elim
  have g' := (r.inU same.symm).resolve_left diff.symm
  exact (tipClear s (f.trans g'.symm) cy o e ⟨i,j⟩).elim

theorem switch_pair (s : r.Scheme k t p q) (pair : Twins r.Adj (r.U x) (r.U w))
    (ne : r.U x ≠ r.U w) (same : r.U x = r.U y) (diff : r.C x ≠ r.C y)
    (cx : Cap g x 3) (cy : Cap g y 3) :
    ∃ f : V → V → Fin 5, Proper g f ∧ Safe g f ∧ Touch g f x ≠ Touch g f w := by
  obtain ⟨u,h⟩ := twinSpare s pair ne same diff cx cy
  refine ⟨_,changeProper s h,changeSafe s _ _,?_⟩
  intro eq
  have seen : 1 ∈ Touch g (changed r k t p q (r.U x) u) w := by
    obtain ⟨z,j,l⟩ := (touches s w).2
    exact ⟨z,j,by simp [changed,changeOne,ne.symm,l]⟩
  rw [← eq] at seen
  obtain ⟨z,_,e⟩ := seen
  unfold changed changeOne at e
  split at e
  · exact high_ne u e
  next h => exact h ⟨rfl,e⟩

end

def NoCommon {V : Type} (g : V → V → Prop) (x y : V) := ∀ z, g x z → ¬ g y z

/-- L1. Three degree-three vertices with pairwise disjoint open neighbourhoods
can receive a five-colouring in which their incident palettes are not all equal. -/
theorem three {V : Type} [Fintype V] {g : V → V → Prop}
    (s : Simple g) (d : AtMost g 4) (al : Aligned g) (all : AllPoles g)
    (x y z : V) (cx : Cap g x 3) (cy : Cap g y 3) (cz : Cap g z 3)
    (xy : NoCommon g x y) (xz : NoCommon g x z) (yz : NoCommon g y z) :
    ∃ f : V → V → Fin 5, Proper g f ∧ Safe g f ∧
      ¬ (Touch g f x = Touch g f y ∧ Touch g f x = Touch g f z) := by
  classical
  obtain ⟨r⟩ := blocks ⟨s,d,al⟩ all
  obtain ⟨k,t,lab⟩ := r.label_exists
  obtain ⟨p,q,sw⟩ := r.palette
  have scheme : r.Scheme k t p q := ⟨lab,sw⟩
  have diff {a b} (h : NoCommon g a b) : r.C a ≠ r.C b := by
    intro e
    obtain ⟨j,i⟩ := card_pos.mp (show 0 < (r.C a).card by rw [r.size]; decide)
    exact h j (r.edge i) (r.edge (e ▸ i : j ∈ r.C b))
  have ab := diff xy
  have ac := diff xz
  have bc := diff yz
  by_contra bad
  have same {f} (h : Proper g f) (l : Safe g f) :
      Touch g f x = Touch g f y ∧ Touch g f x = Touch g f z :=
    Classical.byContradiction (fun k => bad ⟨f,h,l,k⟩)
  let Tie (a b : V) := ∀ f, Proper g f → Safe g f → Touch g f a = Touch g f b
  have tac : Tie x z := fun _ h t => (same h t).2
  have tab : Tie x y := fun _ h t => (same h t).1
  have tbc : Tie y z := fun _ h t => (same h t).1.symm.trans (same h t).2
  have link {a b} (tied : Tie a b) (cap : Cap g b 3) (e : r.U a ≠ r.U b) :
      Twins r.Adj (r.U a) (r.U b) := by
    by_contra missing
    obtain ⟨j,l,u,n⟩ := splitSwatch r.simple r.degree e missing
    have plan : r.Scheme k t j l := ⟨lab,u⟩
    exact distinguish plan cap n (tied _ plan.proper plan.safe)
  have clash {a b c} (tied : Tie a c) (l : Cap g a 3) (m : Cap g b 3) (n : Cap g c 3)
      (e : r.U a = r.U b) (h : r.C a ≠ r.C b) (j : r.U a ≠ r.U c) : False := by
    obtain ⟨f,i,o,t'⟩ := switch_pair scheme (link tied n j) j e h l m
    exact t' (tied f i o)
  by_cases e : r.U x = r.U y
  · apply clash tac cx cy cz e ab
    intro f
    exact bc (((r.inU e.symm).resolve_left ab.symm).trans
      ((r.inU f.symm).resolve_left ac.symm).symm)
  by_cases f : r.U x = r.U z
  · exact clash tab cx cz cy f ac e
  by_cases h : r.U y = r.U z
  · exact clash (a := y) (c := x) (fun w i j => (tab w i j).symm) cy cz cx h bc (Ne.symm e)
  obtain ⟨i,_,_,a,_,b,_⟩ := link tab cy e
  have c := twinEdge r.degree (link tac cz f) a
  exact (twoOnly r.degree e (r.simple.2 _ _ a) (r.simple.2 _ _ b)
    (r.simple.2 _ _ c)).elim (Ne.symm f) (Ne.symm h)

end Quartic.Neon
