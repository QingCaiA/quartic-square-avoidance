import Quartic.Cost

namespace Quartic
open Finset Growth
namespace Exchange

variable {V : Type} [DecidableEq V] {g r : V → V → Prop}
  {R T : Edge V → Edge V → Prop} {e f : Edge V} {X : Part V} {b : ℕ}

def Opp (g : V → V → Prop) (e f : Edge V) :=
  ∃ x y z t, Quad g x y z t ∧ e = {x,y} ∧ f = {z,t}

theorem Opp.mono (sub : Below r g) (o : Opp r e f) : Opp g e f := by
  obtain ⟨x,y,z,t,k,rfl,rfl⟩ := o
  exact ⟨x,y,z,t,⟨sub k.a,sub k.b,sub k.c,sub k.d,k.e,k.f⟩,rfl,rfl⟩

theorem Demand.opp (d : Demand g R X e f) : Opp g e f := by
  obtain ⟨x,y,z,t,k,_,rfl,rfl⟩ := d
  exact ⟨_,_,_,_,k.rot,rfl,rfl⟩

variable [Fintype V]

/-- A local failure of the full opposite relation to give a matching.
The witness starts on a rail of a square at e. -/
def Twist (g : V → V → Prop) (b : ℕ) (e : Edge V) :=
  ∃ S : Part V, S.card ≤ 6*b ∧ Joined (Opp g) S ∧
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬Disjoint i j) ∧
    ∃ x y z t, Quad g x y z t ∧ (e = {x,y} ∨ e = {z,t}) ∧ ({y,z} : Edge V) ∈ S

omit [Fintype V] in
theorem Twist.mono (sub : Below r g) (w : Twist r b e) : Twist g b e := by
  obtain ⟨S,l,h,m,x,y,z,t,p,a,i⟩ := w
  refine ⟨S,l,?_,m,x,y,z,t,⟨sub p.a,sub p.b,sub p.c,sub p.d,p.e,p.f⟩,a,i⟩
  exact fun P nz k => h P nz (fun u hu v hv o => k u hu v hv (o.mono sub))

omit [Fintype V] in
theorem Parallel.no_twist (a : Parallel g T) : ¬Twist g b e := by
  rintro ⟨S,_,h,⟨i,m,j,n,ne,nd⟩,_⟩
  apply nd
  apply (a.1.sep _ ne).2
  refine h (T i) ⟨i,m,a.1.eqv.refl _⟩ ?_ j n
  rintro _ _ _ _ ⟨_,_,_,_,p,rfl,rfl⟩ k
  exact a.1.eqv.trans k (a.2 p)

theorem Best.joined_close (a : Best g R) (X : Part V) (e : Edge V) :
    Joined (Opp g) (cell (close g R X) e) := by
  intro P hx step y hy
  obtain ⟨x,m,px⟩ := hx
  let T := close g R X
  have t : Equivalence T := close_equiv a.1.eqv _ _
  have path : T x y := t.trans (t.symm (cell_mem.mp m)) (cell_mem.mp hy)
  have travel {i j : Edge V} (ki : T e i) (p : P i) (h : R i j) : T e j ∧ P j := by
    rw [← a.real] at h
    apply h (fun f => T e f ∧ P f) ⟨ki,p⟩
    intro u v l b
    have iv : T e v := t.trans b.1 (keep g X (by rw [← a.real]; exact Reach.step l))
    exact ⟨iv,step _ (cell_mem.mpr b.1) _ (cell_mem.mpr iv) l.2 b.2⟩
  have endp := path (fun f => T e f ∧ P f) ⟨cell_mem.mp m,px⟩ (by
    intro u v h k
    rcases h with p|d
    · exact travel k.1 k.2 p
    have j : T e v := t.trans k.1 (Reach.step (.inr d))
    exact ⟨j,step _ (cell_mem.mpr k.1) _ (cell_mem.mpr j) d.opp k.2⟩)
  exact endp.2

theorem twist_of_clash (s : Simple g) (d : AtMost g 4) (a : Best g R) (i : Live g e)
    (small : ∀ f, charged g R {e} f → (cell R f).card ≤ b)
    (h : Clash (close g R {e})) : Twist g b e := by
  classical
  obtain ⟨u,v,m,ne,nd⟩ := h
  let T := close g R {e}
  have t : Equivalence T := close_equiv a.1.eqv g {e}
  have diff : ¬R u v := fun p => nd (a.1.sep p ne).2
  have sub : cell T u ⊆ pool g R {e} := by
    intro f z
    have f1 := t.symm (cell_mem.mp z)
    by_cases f2 : R f u
    · exact changed a.1.eqv (t.trans f1 m) (fun k => diff (a.1.eqv.trans (a.1.eqv.symm f2) k))
    exact changed a.1.eqv f1 f2
  refine ⟨_,(card_le_card sub).trans (few s d i small),a.joined_close _ _,
    ⟨u,cell_mem.mpr (t.refl _),v,cell_mem.mpr m,ne,nd⟩,?_⟩
  obtain ⟨f,w,k⟩ := mem_biUnion.mp (show u ∈ pool g R {e} from sub (cell_mem.mpr (t.refl _)))
  obtain ⟨_,⟨x,y,z,l,p,⟨_,n⟩,rfl,rfl⟩,_⟩ := (mem_filter.mp w).2
  rw [mem_singleton,mem_singleton] at n
  refine ⟨x,y,z,l,p,?_,cell_mem.mpr (t.symm (keep g _ (cell_mem.mp k)))⟩
  by_cases w1 : ({x,y} : Edge V) = e
  · exact .inl w1.symm
  exact .inr (Classical.byContradiction fun h' => n (iff_of_false w1 (Ne.symm h')))

end Exchange
end Quartic

