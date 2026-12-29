import Quartic.Labels
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {B : V → V → V} {D : V → V → V → Prop}
  {x y z v w : V}

private theorem at_anchor (f : Frame g) (s : Anchor g B) (d : Switch g B D)
    (u : Extra g B x y v) :
    raw g B D x v = raw g B D y (B x y) ∨ raw g B D y v = raw g B D x (B x y) := by
  by_cases dir : D x y v
  · left
    rw [tag_current f s u dir,s.swap u.poles.ne,base_tag f s u.poles.rev u.col.rev]
  right
  rw [tag_current f s (u.rev s) ((d.poles (u.rev s)).mpr dir),← s.swap u.poles.ne,
    base_tag f s u.poles u.col]

theorem rect (f : Frame g) (s : Anchor g B) (d : Switch g B D)
    (p : Poles g x y) (u : Common g x y v) (i : Common g x y w) (ne : v ≠ w) :
    raw g B D x v = raw g B D y w ∨ raw g B D y v = raw g B D x w := by
  by_cases a : v = B x y
  · subst v
    exact (at_anchor f s d ⟨p,i,ne.symm⟩).symm.imp Eq.symm Eq.symm
  let e : Extra g B x y v := ⟨p,u,a⟩
  by_cases b : w = B x y
  · subst w
    exact at_anchor f s d e
  let j : Extra g B x y w := ⟨p,i,b⟩
  by_cases h : D x y v
  · right
    rw [tag_private f s (e.rev s) ((d.poles e).mp h),
      tag_private f s j ((d.columns e j ne).mp h),spare_swap]
  have k := (d.columns j e ne.symm).mpr h
  left
  rw [tag_private f s e h,tag_private f s (j.rev s) ((d.poles j).mp k),spare_swap]

theorem raw_safe (f : Frame g) (s : Anchor g B) (d : Switch g B D)
    (ind : Separated g) : Safe g (raw g B D) := by
  intro x v y w a b c e xy vw
  have sy {a b} (i : g a b) := (raw_proper f s d).sym i
  by_cases k : ¬Small g x ∧ ¬Small g y
  · rw [sy b,sy e]
    exact rect f s d ⟨xy,k.1,k.2⟩ ⟨a,f.sg.2 _ _ b⟩ ⟨f.sg.2 _ _ e,c⟩ vw
  have m : ¬Small g v ∧ ¬Small g w := by
    by_cases l : Small g x
    · exact ⟨ind a l,ind (f.sg.2 _ _ e) l⟩
    have n : Small g y := Classical.byContradiction (fun n => k ⟨l,n⟩)
    exact ⟨ind (f.sg.2 _ _ b) n,ind c n⟩
  rw [sy a,sy c]
  exact (rect f s d ⟨vw,m.1,m.2⟩ ⟨f.sg.2 _ _ a,e⟩ ⟨b,f.sg.2 _ _ c⟩ xy).imp id Eq.symm

/-- A repeated original label can appear away from its edge only on an
opposite side of a square, at a vertex of degree at most two. -/
theorem origin (f : Frame g) (s : Anchor g B) (e : g x v)
    (t : raw g B D x v = mainTag y w) :
    g y w ∧ (({x,v} : Edge V) = {y,w} ∨
    ∃ a b i j, ({x,v} : Edge V) = {a,b} ∧ ({y,w} : Edge V) = {i,j} ∧
      Quad g i j a b ∧ Small g b) := by
  have other {a b} (u : Mark g B a b) (k : raw g B D a b = mainTag y w) :
      g y w ∧ ∃ i j, ({y,w} : Edge V) = {i,j} ∧ Quad g i j a b ∧ Small g b := by
    obtain ⟨z,r⟩ := u
    by_cases h : D a z b
    · rw [tag_current f s r h] at k
      have eq := Sum.inl.inj k
      have edge := r.hub s
      have gyw := (live_pair f.sg).mp (show Live g {y,w} from ⟨_,_,edge.2,eq.symm⟩)
      exact ⟨gyw,_,_,eq.symm,⟨edge.2,f.sg.2 _ _ edge.1,r.col.1,f.sg.2 _ _ r.col.2,
        r.poles.ne.symm,r.other.symm⟩,r.low s⟩
    rw [tag_private f s r h] at k
    contradiction
  by_cases a : Mark g B x v
  · obtain ⟨l,i,j,h,r,m⟩ := other a t
    exact ⟨l,Or.inr ⟨x,v,i,j,rfl,h,r,m⟩⟩
  by_cases b : Mark g B v x
  · rw [raw_sym f s x v] at t
    obtain ⟨l,i,j,h,r,m⟩ := other b t
    exact ⟨l,Or.inr ⟨v,x,i,j,pair_comm _ _,h,r,m⟩⟩
  rw [ordinary a b] at t
  have eq := Sum.inl.inj t
  exact ⟨(live_pair f.sg).mp ⟨_,_,e,eq.symm⟩,Or.inl eq⟩

theorem spare_support (f : Frame g) (s : Anchor g B)
    (t : raw g B D x v = spare y w) : y ∈ ({x,v} : Edge V) ∨ w ∈ ({x,v} : Edge V) := by
  have oneSide {a b} (m : Mark g B a b) (u : raw g B D a b = spare y w) :
      a = y ∨ a = w := by
    obtain ⟨z,r⟩ := m
    by_cases h : D a z b
    · rw [tag_current f s r h] at u
      contradiction
    rw [tag_private f s r h] at u
    have z' : a ∈ ({y,w} : Edge V) := Sum.inr.inj u ▸ mem_insert_self _ _
    rwa [mem_insert,mem_singleton] at z'
  by_cases a : Mark g B x v
  · rcases oneSide a t with e|e <;> subst x <;> simp
  by_cases b : Mark g B v x
  · rw [raw_sym f s x v] at t
    rcases oneSide b t with e|e <;> subst v <;> simp
  rw [ordinary a b] at t
  contradiction

end Quartic
