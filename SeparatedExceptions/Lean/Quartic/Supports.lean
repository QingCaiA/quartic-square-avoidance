import Quartic.Contact
namespace Quartic
open Finset Growth

variable {V C : Type} [DecidableEq V] {g r : V → V → Prop} {F : Edge V → C}
  {e f : Edge V} {q : ℕ}

abbrev Part (V : Type) := Finset (Edge V)

noncomputable def support (M : Part V) : Finset V := M.biUnion id

theorem in_support {M : Part V} {x : V} : x ∈ support M ↔ ∃ e ∈ M, x ∈ e :=
  mem_biUnion

theorem hop_equiv (g : V → V → Prop) (F : Edge V → C) : Equivalence (Reach (Hop g F)) :=
  Growth.equiv fun {_ _} h => h.flip

variable [Fintype V]

noncomputable def partOf (g : V → V → Prop) (F : Edge V → C) :=
  cell (Reach (Hop g F))

noncomputable def parts (g : V → V → Prop) (F : Edge V → C) :=
  (edges g).image (partOf g F)

theorem part_eq (h : Reach (Hop g F) e f) : partOf g F e = partOf g F f := by
  have a := hop_equiv g F
  ext z
  unfold partOf
  rw [cell_mem,cell_mem]
  exact ⟨a.trans (a.symm h),a.trans h⟩

theorem own (g : V → V → Prop) (F : Edge V → C) (e : Edge V) : e ∈ partOf g F e :=
  cell_mem.mpr ((hop_equiv g F).refl _)

theorem part_on {M : Part V} (h : M ∈ parts g F) (m : e ∈ M) :
    Live g e ∧ partOf g F e = M := by
  obtain ⟨f,i,rfl⟩ := mem_image.mp h
  have t := cell_mem.mp m
  exact ⟨live_end (ed.mp i) t,(part_eq t).symm⟩

theorem part_nonempty {M : Part V} (h : M ∈ parts g F) :
    M.Nonempty ∧ (support M).Nonempty := by
  obtain ⟨f,i,rfl⟩ := mem_image.mp h
  obtain ⟨x,y,_,rfl⟩ := ed.mp i
  exact ⟨⟨_,own _ _ _⟩,⟨x,in_support.mpr ⟨_,own _ _ _,by simp⟩⟩⟩

theorem part_disjoint {M N : Part V} (h : M ∈ parts g F) (k : N ∈ parts g F)
    (ne : M ≠ N) : Disjoint M N := by
  rw [disjoint_left]
  exact fun _ a b => ne ((part_on h a).2.symm.trans (part_on k b).2)

theorem part_match {M : Part V} (k : DistinctAt g F) (h : M ∈ parts g F) :
    Matching M := by
  intro a m b n ne
  obtain ⟨l,e⟩ := part_on h m
  have j := (part_on h n).1
  rw [← e] at n
  exact Classical.byContradiction fun z => k _ _ l j ne z (same_ink (cell_mem.mp n))

theorem support_joined (s : Simple g) (sub : Below g r) {M : Part V}
    (h : M ∈ parts g F) : Joined r (support M) := by
  intro P hx step y hy
  obtain ⟨x,xi,px⟩ := hx
  obtain ⟨a,m,xa⟩ := in_support.mp xi
  obtain ⟨b,n,yb⟩ := in_support.mp hy
  have ap : ∀ z ∈ a, P z := by
    obtain ⟨u,v,e,rfl⟩ := (part_on h m).1
    intro z zp
    have az : z ∈ support M := in_support.mpr ⟨_,m,zp⟩
    rw [mem_insert,mem_singleton] at xa zp
    rcases xa with rfl|rfl <;> rcases zp with rfl|rfl
    · exact px
    · exact step _ xi _ az (sub e) px
    · exact step _ xi _ az (sub (s.2 _ _ e)) px
    exact px
  have path : Reach (Hop g F) a b := cell_mem.mp (show b ∈ partOf g F a by
    rw [(part_on h m).2]; exact n)
  have dest := path (fun e => e ∈ M ∧ ∀ z ∈ e, P z) ⟨m,ap⟩ (by
    intro e f w he
    have mf : f ∈ M := by
      rw [← (part_on h he.1).2]
      exact cell_mem.mpr (Reach.step w)
    refine ⟨mf,?_⟩
    obtain ⟨_,i,j,k,l,t,rfl,rfl⟩ := w
    intro z mz
    have sf : z ∈ support M := in_support.mpr ⟨_,mf,mz⟩
    have si : i ∈ support M := in_support.mpr ⟨_,he.1,by simp⟩
    have sj : j ∈ support M := in_support.mpr ⟨_,he.1,by simp⟩
    rw [mem_insert,mem_singleton] at mz
    rcases mz with rfl|rfl
    · exact step _ sj _ sf (sub t.b) (he.2 _ (by simp))
    exact step _ si _ sf (sub (s.2 _ _ t.d)) (he.2 _ (by simp)))
  exact dest.2 y yb

theorem paint_parts (s : Simple g) (k : DistinctAt g F)
    (safe : Safe g (fun x y => F {x,y})) (p : Paint support (parts g F) q) : Free g q := by
  obtain ⟨f,proper⟩ := p
  have mem {x y} (e : g x y) : partOf g F {x,y} ∈ parts g F :=
    mem_image.mpr ⟨_,ed.mpr ⟨_,_,e,rfl⟩,rfl⟩
  have across {x y z t} (a : Quad g x y z t) (h : F {x,y} = F {z,t}) :
      f (partOf g F {x,y}) = f (partOf g F {z,t}) :=
    congrArg f (part_eq (Reach.step ⟨h,_,_,_,_,a,rfl,rfl⟩))
  refine ⟨fun x y => f (partOf g F {x,y}),⟨?_,?_⟩,?_⟩
  · intro x y _
    rw [pair_comm]
  · intro x y z a b eq
    have same : partOf g F {x,y} = partOf g F {x,z} := by
      by_contra ne
      exact proper _ (mem a) _ (mem b) ne
        ⟨x,in_support.mpr ⟨_,own _ _ _,by simp⟩,in_support.mpr ⟨_,own _ _ _,by simp⟩⟩ eq
    have m := own g F ({x,z} : Edge V)
    rw [← same] at m
    have e : ({x,y} : Edge V) = {x,z} := by
      by_contra ne
      exact disjoint_left.mp (part_match k (mem a) _ (own _ _ _) _ m ne)
        (show x ∈ ({x,y} : Edge V) by simp) (by simp)
    have iy : y ∈ ({x,z} : Edge V) := e ▸ (show y ∈ ({x,y} : Edge V) by simp)
    rw [mem_insert,mem_singleton] at iy
    exact iy.resolve_left (sep s a).symm
  intro x y z t a b c d i j
  have sq : Quad g x y z t := ⟨a,b,c,d,i,j⟩
  exact (safe a b c d i j).imp (across sq) (across sq.rot)

end Quartic

