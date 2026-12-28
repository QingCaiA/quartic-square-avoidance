import Quartic.LastRung
namespace Quartic
open Finset Growth Exchange
namespace Comb

variable {n : ℕ} {i j : Fin (n+1)} {a b : B n} {F : Edge (V n) → Label n}

noncomputable def bar (i : Fin (n+1)) (a : B n) : Edge (V n) :=
  {put i (a,0),put i (a,1)}

noncomputable def bars (i : Fin (n+1)) := (univ : Finset (B n)).image (bar i)

theorem vertical_edge (a : B n) : adj (a,0) (a,1) :=
  .inl ⟨rfl,by change (0 : Fin 2) ≠ 1; decide⟩

theorem bar_live (i : Fin (n+1)) (a : B n) : Live graph (bar i a) :=
  ⟨_,_,edge i (vertical_edge a),rfl⟩

theorem bar_colour (f : Encoded F) (i : Fin (n+1)) (a : B n) : F (bar i a) = (i,∅) := by
  unfold bar
  rw [f.1 _ _ (edge i (vertical_edge a)),read_pair i (vertical_edge a),zero_mark.mpr rfl]

theorem bar_inj (i : Fin (n+1)) : Function.Injective (bar i) := by
  intro a b h
  have w : put i (a,0) ∈ bar i b := h ▸ (mem_insert_self _ _ : put i (a,0) ∈ bar i a)
  unfold bar at w
  rw [mem_insert,mem_singleton] at w
  exact w.elim (fun k => (Prod.mk.inj (inject _ k)).1) (fun k => (Prod.mk.inj (inject _ k)).1)

theorem bar_count (i : Fin (n+1)) : (bars i).card = (n+1)*2 := by
  unfold bars
  rw [card_image_of_injective _ (bar_inj i),card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

/-- Both copies of an edge of the underlying comb, before the extra chords. -/
def tree (a b : B n) := base a b ∧ ¬(a.2 = 1 ∧ b.2 = 1)

theorem tree_adj (e : tree a b) (t : Fin 2) : adj (a,t) (b,t) :=
  .inr ⟨e.1,rfl,fun h => e.2 ⟨h.1.1,h.2.1⟩⟩

theorem one_hop (f : Encoded F) (i : Fin (n+1)) (e : tree a b) :
    Hop graph F (bar i a) (bar i b) := by
  have j : Quad graph (put i (a,0)) (put i (a,1)) (put i (b,1)) (put i (b,0)) := by
    refine ⟨edge i (vertical_edge _),edge i (tree_adj e 1),
      simple.2 _ _ (edge i (vertical_edge _)),simple.2 _ _ (edge i (tree_adj e 0)),?_,?_⟩ <;>
      intro h <;> exact sep base_s e.1 (Prod.mk.inj (inject i h)).1
  exact ⟨(bar_colour f i a).trans (bar_colour f i b).symm,_,_,_,_,j,rfl,pair_comm _ _⟩

theorem spine (f : Encoded F) (i j : Fin (n+1)) :
    Reach (Hop graph F) (bar i (0,0)) (bar i (j,0)) := by
  obtain ⟨j,h⟩ := j
  induction j with
  | zero => exact (hop_equiv graph F).refl _
  | succ j ih =>
    have l : j < n+1 := by omega
    have e : tree ((⟨j,l⟩ : Fin (n+1)),0) (⟨j+1,h⟩,0) :=
      ⟨.inr ⟨rfl,.inl rfl⟩,fun z => (by decide : (0 : Fin 2) ≠ 1) z.1⟩
    exact (hop_equiv graph F).trans (ih l) (Reach.step (one_hop f i e))

theorem actual (f : Encoded F) (i : Fin (n+1)) :
    partOf graph F (bar i (0,0)) = bars i := by
  classical
  ext e
  constructor
  · intro p
    have h := cell_mem.mp p
    have c := (same_ink h).symm.trans (bar_colour f i (0,0))
    obtain ⟨x,y,⟨j,a,b,t,rfl,rfl⟩,rfl⟩ := live_end (bar_live _ _) h
    rw [f.1 _ _ (edge j t),read_pair j t] at c
    obtain ⟨rfl,m⟩ := Prod.mk.inj c
    have eq := zero_mark.mp m
    have ne : a.2 ≠ b.2 := (t.resolve_right (fun z => sep base_s z.1 eq)).2
    refine mem_image.mpr ⟨a.1,mem_univ _,?_⟩
    rcases show (a.2 = 0 ∧ b.2 = 1) ∨ (a.2 = 1 ∧ b.2 = 0) by omega with w|w
    · unfold bar
      rw [← w.1,← w.2]
      have k : (a.1,b.2) = b := Prod.ext eq rfl
      rw [k]
    unfold bar
    rw [pair_comm,← w.2,← w.1]
    have k : (a.1,b.2) = b := Prod.ext eq rfl
    rw [k]
  intro e0
  obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp e0
  apply cell_mem.mpr
  by_cases eq : a = 0
  · subst a
    exact spine f i j
  have t : tree (j,0) (j,a) :=
    ⟨.inl ⟨rfl,Ne.symm eq⟩,fun z => (by decide : (0 : Fin 2) ≠ 1) z.1⟩
  exact (hop_equiv graph F).trans (spine f i j) (Reach.step (one_hop f i t))

private theorem in_all {W C : Type} [DecidableEq W] [Fintype W]
    {g : W → W → Prop} {f : Edge W → C} {e : Edge W} (h : Live g e) :
    partOf g f e ∈ parts g f := mem_image.mpr ⟨e,ed.mpr h,rfl⟩

theorem included (f : Encoded F) (i : Fin (n+1)) : bars i ∈ parts graph F := by
  rw [← actual f i]
  exact in_all (bar_live _ _)

theorem bars_inj : Function.Injective (bars (n := n)) := by
  intro i j h
  obtain ⟨F,f⟩ := coded (n := n)
  have p : bar i (0,0) ∈ bars j := h ▸
    (mem_image.mpr ⟨_,mem_univ _,rfl⟩ : bar i (0,0) ∈ bars i)
  obtain ⟨a,_,w⟩ := mem_image.mp p
  have e := congrArg F w
  rw [bar_colour f,bar_colour f] at e
  exact (Prod.mk.inj e).1.symm

theorem contact (i j : Fin (n+1)) : Over support (bars i) (bars j) := by
  have each (a b : Fin (n+1)) : (Sum.inr {a,b} : V n) ∈ support (bars a) := by
    have e : put a ((b,1),1) = Sum.inr {a,b} := by simp [put]
    refine in_support.mpr ⟨bar a (b,1),mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    unfold bar
    rw [e]
    simp
  exact ⟨_,each i j,by rw [pair_comm]; exact each j i⟩

end Comb
end Quartic

