import Quartic.Density
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {S T : Finset V} {x y z u v t : V} {q : ℕ}

def Only (g : V → V → Prop) (x y z t : V) :=
  ∀ ⦃u v⦄, Quad g x y u v → u = z ∧ v = t

omit [Fintype V] in
theorem Only.read (s : Simple g) (o : Only g x y z t)
    {a b : V} (h : ({a,b} : Edge V) = {x,y}) (p : Quad g a b u v) :
    ({u,v} : Edge V) = {z,t} := by
  have ha : a ∈ ({x,y} : Edge V) := h ▸ mem_insert_self _ _
  have hb : b ∈ ({x,y} : Edge V) := h ▸ (by simp : b ∈ ({a,b} : Edge V))
  rw [mem_insert,mem_singleton] at ha hb
  have ne := sep s p.a
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · obtain ⟨rfl,rfl⟩ := o p
    rfl
  · obtain ⟨rfl,rfl⟩ := o (p.rev s)
    exact pair_comm _ _
  contradiction

theorem no_private (u : Critical g q) (l : 13 ≤ q)
    (p : Quad g x y z t) (a : Only g x y z t) (b : Only g z t x y) : False := by
  obtain ⟨s,d,_,no,sm⟩ := u
  let B : Finset (Edge V) := {{x,y},{z,t}}
  have dj : Disjoint ({x,y} : Edge V) {z,t} := by
    rw [disjoint_left]
    intro w m h
    simp only [mem_insert,mem_singleton] at m h
    rcases m with rfl|rfl <;> rcases h with e|e
    · exact p.e e
    · exact sep s p.d e.symm
    · exact sep s p.b e
    exact p.f e
  have c : Bundle g B := by
    refine ⟨?_,?_,?_⟩
    · intro e m
      simp only [B,mem_insert,mem_singleton] at m
      exact m.elim (fun h => ⟨_,_,p.a,h⟩) (fun h => ⟨_,_,p.c,h⟩)
    · intro e m f h ne
      simp only [B,mem_insert,mem_singleton] at m h
      rcases m with rfl|rfl <;> rcases h with rfl|rfl
      · contradiction
      · exact dj
      · exact dj.symm
      contradiction
    intro i j k r w h
    simp only [B,mem_insert,mem_singleton] at h ⊢
    exact h.elim (fun m => .inr (a.read s m w)) (fun m => .inl (b.read s m w))
  have k : B.card ≤ 2 := card_le_two
  have peel := bundle_peel (q := q) s d c (by omega)
  exact no ((peel_iff s peel (by omega)).mpr
    (sm _ peel.base peel.sub ⟨x,y,p.a,fun e => e.2 (mem_insert_self _ _)⟩))

omit [Fintype V] in
theorem full_neighbours (d : AtMost g 4) (l : 3 ≤ localDeg g S u)
    (a : g u x) (b : g u y) (o : x ∉ S) (ne : x ≠ y) : y ∈ S := by
  classical
  by_contra h
  have c := d u (insert x (insert y (S.filter (g u)))) (by
    intro z i
    rw [mem_insert,mem_insert] at i
    rcases i with rfl|rfl|m
    · exact a
    · exact b
    exact (mem_filter.mp m).2)
  rw [card_insert_of_not_mem (by simp [ne,o]),card_insert_of_not_mem (by simp [h])] at c
  unfold localDeg at l
  omega

namespace Peak

omit [Fintype V] in
theorem leg (s : Simple g) (d : AtMost g 4) (m : Peak g T S) (a : u ∈ S) (b : v ∈ S)
    (h : 3 ≤ localDeg g S u) (p : Quad g u x y v) (o : x ∉ S) (r : y ∉ S) :
    Only g u x y v := by
  intro z t w
  have it := full_neighbours d h p.a (s.2 _ _ w.d) o w.f
  have oz : z ∉ S := fun j => w.e (m.unique s o a j (s.2 _ _ p.a) w.b)
  have zy := m.thin s ⟨o,_,a,s.2 _ _ p.a⟩ ⟨oz,_,it,w.c⟩ ⟨r,_,b,p.c⟩ w.b p.b
  subst z
  exact ⟨rfl,m.unique s r it b w.c p.c⟩

theorem stays (u : Critical g q) (l : 13 ≤ q) (m : Peak g T S) (a : x ∈ S) (b : y ∈ S)
    (h : 3 ≤ localDeg g S x) (k : 3 ≤ localDeg g S y) (p : Quad g x y z t) :
    t ∈ S ∧ z ∈ S := by
  have s := u.1
  have d := u.2.1
  have it : t ∈ S := by
    by_contra o
    have oz : z ∉ S := fun c => p.e (m.unique s o a c p.d (s.2 _ _ p.c))
    have i := (p.rev s).rot
    have j := m.leg s d a b h i o oz
    have w := m.leg s d b a k p.rot oz o
    refine no_private u l i j ?_
    intro r v e
    exact (w (e.rev s)).symm
  exact ⟨it,Classical.byContradiction (fun oz =>
    p.f (m.unique s oz b it (s.2 _ _ p.b) p.c))⟩

end Peak
end Quartic
