import Quartic.Across
namespace Quartic
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {q n : ℕ} {x y z t : V} {B : Finset (Edge V)}

theorem matching_bound (s : Simple g) (d : AtMost g 4) {k : ℕ} (m : B.card ≤ k)
    (l : ∀ e ∈ B, Live g e) : (B.biUnion (rim g)).card ≤ k*6 := by
  refine card_biUnion_le.trans ?_
  have le : ∑ e ∈ B, (rim g e).card ≤ ∑ _e ∈ B, (6 : ℕ) :=
    sum_le_sum (fun e h => rim_size s d (l e h))
  have mul (a : ℕ) : a • (6 : ℕ) = a*6 := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul, ih, Nat.succ_mul]
  rw [sum_const,mul] at le
  exact le.trans (Nat.mul_le_mul_right _ m)

/-- A matching closed under taking the opposite edge in every square it meets. -/
structure Bundle (g : V → V → Prop) (B : Finset (Edge V)) : Prop where
  live : ∀ e ∈ B, Live g e
  matching : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → Disjoint e f
  closes : ∀ ⦃x y z t⦄, Quad g x y z t → ({x,y} : Edge V) ∈ B → ({z,t} : Edge V) ∈ B

def restOf (g : V → V → Prop) (B : Finset (Edge V)) (x y : V) := g x y ∧ ({x,y} : Edge V) ∉ B

omit [Fintype V] in
theorem rest_simple (s : Simple g) (B : Finset (Edge V)) : Simple (restOf g B) := by
  refine ⟨fun _ e => s.1 _ e.1,fun x y e => ⟨s.2 _ _ e.1,?_⟩⟩
  rw [pair_comm]
  exact e.2

theorem bundle_peel (s : Simple g) (d : AtMost g 4) (b : Bundle g B)
    (m : B.card * 6 < q) : Peel g (restOf g B) (fun e f => e = f ∨ (e ∈ B ∧ f ∈ B)) q := by
  classical
  have sr := rest_simple s B
  refine ⟨sr,fun {_ _} e => e.1,⟨fun _ => .inl rfl,?_,?_⟩,?_,?_,?_⟩
  · rintro e f (rfl|⟨u,v⟩)
    · exact .inl rfl
    exact .inr ⟨v,u⟩
  · rintro e f h (rfl|⟨u,v⟩) l
    · exact l
    rcases l with rfl|⟨_,w⟩
    · exact .inr ⟨u,v⟩
    exact .inr ⟨u,w⟩
  · intro e f r ne
    obtain ⟨u,v⟩ := r.resolve_left ne
    refine ⟨b.live _ u,?_,b.matching e u f v ne⟩
    rintro ⟨x,y,p,rfl⟩
    exact p.2 u
  · rintro _ ⟨x,y,e,rfl⟩ no
    have u : ({x,y} : Edge V) ∈ B := Classical.byContradiction
      (fun k => no ⟨x,y,⟨e,k⟩,rfl⟩)
    apply lt_of_le_of_lt _ m
    apply le_trans _ (matching_bound s d le_rfl b.live)
    apply card_le_card
    apply biUnion_subset_biUnion_of_subset_left
    intro a h
    exact (cell_mem.mp h).elim (fun eq => eq ▸ u) And.right
  intro x y z w p
  by_cases u : ({x,y} : Edge V) ∈ B
  · exact .inr (.inl (.inr ⟨u,b.closes p u⟩))
  by_cases v : ({y,z} : Edge V) ∈ B
  · exact .inr (.inr (.inr ⟨v,b.closes p.rot v⟩))
  exact .inl ⟨⟨p.a,u⟩,⟨p.b,v⟩,⟨p.c,fun a => u (b.closes p.rot.rot a)⟩,
    ⟨p.d,fun a => v (b.closes p.rot.rot.rot a)⟩,p.e,p.f⟩

namespace Strip
variable {L : Strip g n} {i : ℤ}

noncomputable def slice (L : Strip g n) (i : ℤ) : Finset (Edge V) := by
  classical exact univ.filter (fun e => ∃ x y, L.Item i x y ∧ e = {x,y})

theorem on_slice {e : Edge V} : e ∈ L.slice i ↔ ∃ x y, L.Item i x y ∧ e = {x,y} := by
  classical simp [slice]

theorem Window.take (w : L.Window i) :
    ({x,y} : Edge V) ∈ L.slice i ↔ L.Taken i x y := by
  rw [on_slice]
  constructor
  · rintro ⟨u,v,b,p⟩
    have hx : x ∈ ({u,v} : Edge V) := p ▸ mem_insert_self _ _
    have hy : y ∈ ({u,v} : Edge V) := p ▸ (by simp : y ∈ ({x,y} : Edge V))
    have ne := sep w.s ((live_pair w.s).mp (show Live g {x,y} from ⟨u,v,w.item_edge b,p⟩))
    rw [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact .inl b
    · exact .inr b
    contradiction
  rintro (h|h)
  · exact ⟨_,_,h,rfl⟩
  exact ⟨_,_,h,pair_comm _ _⟩

theorem Window.bound (w : L.Window i) : (L.slice i).card ≤ 4 := by
  classical
  let F (j : ℤ) := (L.slice i).filter (fun e => ∃ b x, L.Extra j b x ∧ e = {L.v j b,x})
  have single (j : ℤ) (sj : Site n j) : (F j).card ≤ 1 := by
    apply card_le_one.mpr
    intro e h f k
    obtain ⟨b,x,p,rfl⟩ := (mem_filter.mp h).2
    obtain ⟨c,y,t,rfl⟩ := (mem_filter.mp k).2
    obtain ⟨rfl,rfl⟩ := L.unique w.s w.a w.h sj p t
    rfl
  let R := ({ {L.v i false,L.v (i+1) false}, {L.v i true,L.v (i+1) true} } : Finset (Edge V))
  have sub : L.slice i ⊆ R ∪ (F (i-1) ∪ F (i+2)) := by
    intro e he
    obtain ⟨x,y,h,rfl⟩ := on_slice.mp he
    rcases h with ⟨b,rfl,rfl⟩|⟨j,k,b,t,rfl,p,_⟩
    · apply mem_union_left
      cases b <;> simp [R]
    apply mem_union_right
    rcases t with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he,b,_,p,rfl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨he,b,_,p,rfl⟩)
  have r : R.card ≤ 2 := card_le_two
  have u := single (i-1) (w.site (by omega) (by omega))
  have v := single (i+2) (w.site (by omega) (by omega))
  have a := card_union_le (F (i-1)) (F (i+2))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem Window.bundle (w : L.Window i) : Bundle g (L.slice i) := by
  have live : ∀ e ∈ L.slice i, Live g e := by
    intro e h
    obtain ⟨x,y,t,rfl⟩ := on_slice.mp h
    exact ⟨x,y,w.item_edge t,rfl⟩
  have atx {x : V} {e : Edge V} (h : e ∈ L.slice i) (m : x ∈ e) :
      ∃ y, L.Taken i x y ∧ e = {x,y} := by
    obtain ⟨u,v,t,rfl⟩ := on_slice.mp h
    rw [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨_,.inl t,rfl⟩
    exact ⟨_,.inr t,pair_comm _ _⟩
  refine ⟨live,?_,fun {_ _ _ _} p h => w.take.mpr (w.opposite (w.take.mp h) p)⟩
  intro e a f b ne
  rw [disjoint_left]
  intro z hz uz
  obtain ⟨y,p,rfl⟩ := atx (x := z) a hz
  obtain ⟨t,q,rfl⟩ := atx (x := z) b uz
  exact ne (by rw [w.matching p q])

end Strip

/-- A local reduction with no restriction on triangles or square loads. -/
theorem strip_reduction (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (L : Strip g n) (a : Calm L) (l : 25 ≤ n) :
    ∃ B : Finset (Edge V), B.Nonempty ∧ B.card ≤ 4 ∧ Bundle g B := by
  obtain ⟨i,p,r,t⟩ := L.findCut s a d av l
  have w : L.Window i := ⟨s,d,a,p,by omega,t⟩
  exact ⟨_,⟨_,Strip.on_slice.mpr ⟨_,_,.inl ⟨false,rfl,rfl⟩,rfl⟩⟩,w.bound,w.bundle⟩

theorem critical_strip (u : Critical g q) (hq : 25 ≤ q)
    (L : Strip g n) (l : 25 ≤ n) : ¬ Calm L := by
  intro a
  obtain ⟨s,d,av,no,small⟩ := u
  obtain ⟨B,⟨e,t⟩,m,b⟩ := strip_reduction s d av L a l
  obtain ⟨x,y,p,rfl⟩ := b.live e t
  have w := bundle_peel (q := q) s d b (by omega)
  obtain ⟨c,h,k⟩ := small _ w.base w.sub ⟨x,y,p,fun z => z.2 t⟩
  obtain ⟨f,r,v,_⟩ := extend s w (by omega) h k
  exact no ⟨f,r,v⟩

end Quartic
