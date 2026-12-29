import Quartic.Squares
namespace Quartic
open Finset
variable {V : Type} [DecidableEq V] {g : V → V → Prop}
  {x y z w u v : V} {p : Link g → Prop}

/-- When opposite rails meet at the far end, their far edges coincide.
This excludes the cone over a four-vertex path on distinct vertices. -/
def NoFan (g : V → V → Prop) :=
  ∀ ⦃x y z w u v⦄, Quad g x y z w → Quad g x y u v → z = v → w = u

def Choice (g : V → V → Prop) (p : Link g → Prop) :=
  (∀ l, p l ↔ ¬ p (flip l)) ∧ Sparse side p

theorem one (c : Choice g p) (s : Quad g x y z w) : p (link s) ∨ p (link s.rot) := by
  by_cases h : p (link s.rot)
  · exact Or.inr h
  exact Or.inl ((c.1 _).mpr (by rw [flip_link]; assumption))

theorem first (s : Quad g x y z w) : ({x,y} : Edge V) ∈ side (link s) := mem_insert_self _ _

theorem last (s : Quad g x y z w) : ({z,w} : Edge V) ∈ side (link s) := by
  rw [← turn s]
  exact first _

theorem alt (h : Simple g) (s : Quad g x y z w) : ({x,y} : Edge V) ∉ side (link s.rot) := by
  intro k
  change ({x,y} : Edge V) ∈ ({{y,z},{w,x}} : Finset (Edge V)) at k
  rw [mem_insert,mem_singleton] at k
  rcases k with eq|eq
  · have a : x ∈ ({y,z} : Edge V) := eq ▸ mem_insert_self _ _
    rw [mem_insert,mem_singleton] at a
    exact a.elim (sep h s.a) s.e
  · have a : y ∈ ({w,x} : Edge V) := eq ▸ (by simp : y ∈ ({x,y} : Edge V))
    rw [mem_insert,mem_singleton] at a
    exact a.elim s.f (sep h s.a).symm

/-- Completing the third square of a three-column rectangle rules
out the same-rail collision for either choice on that square. -/
theorem rail (h : Simple g) (c : Choice g p) (s : Quad g x y z w)
    (t : Quad g x y z v) (a : p (link s)) (b : p (link t)) : w = v := by
  by_cases d : w = v
  · exact d
  have st : link s ≠ link t := by
    intro eq
    have k := last s
    rw [eq] at k
    change ({z,w} : Edge V) ∈ ({{x,y},{z,v}} : Finset (Edge V)) at k
    rw [mem_insert,mem_singleton] at k
    have l := k.resolve_left (corner s h).symm
    have m : w ∈ ({z,v} : Edge V) := l ▸ (by simp : w ∈ ({z,w} : Edge V))
    rw [mem_insert,mem_singleton] at m
    exact m.elim (sep h s.c).symm d
  let q : Quad g x w z v := ⟨h.2 _ _ s.d,h.2 _ _ s.c,t.c,t.d,s.e,d⟩
  have cross : Meet side (link s) (link t) := ⟨st,_,first s,first t⟩
  have block (l : Link g) (hl : p l) (hm : ({x,y} : Edge V) ∉ side l)
      (j : Over side (link s) l ∨ Over side (link t) l) : False := by
    have sl : link s ≠ l := fun e => hm (e ▸ first s)
    have tl : link t ≠ l := fun e => hm (e ▸ first t)
    exact j.elim (fun i => tl (c.2 _ _ _ a b hl cross ⟨sl,i⟩))
      (fun i => sl (c.2 _ _ _ b a hl ⟨st.symm,_,first t,first s⟩ ⟨tl,i⟩))
  exfalso
  rcases one c q with l|l
  · refine block _ l ?_ (Or.inr ⟨_,last t,last q⟩)
    change ({x,y} : Edge V) ∉ ({{x,w},{z,v}} : Finset (Edge V))
    intro m
    rw [mem_insert,mem_singleton] at m
    have e := m.resolve_right (corner t h)
    have k : y ∈ ({x,w} : Edge V) := e ▸ (by simp : y ∈ ({x,y} : Edge V))
    rw [mem_insert,mem_singleton] at k
    exact k.elim (sep h s.a).symm s.f
  · refine block _ l ?_ (Or.inl ⟨_,last s,?_⟩)
    · change ({x,y} : Edge V) ∉ ({{w,z},{v,x}} : Finset (Edge V))
      rw [pair_comm w z,pair_comm v x]
      intro m
      rw [mem_insert,mem_singleton] at m
      have e := m.resolve_left (corner s h)
      have k : y ∈ ({x,v} : Edge V) := e ▸ (by simp : y ∈ ({x,y} : Edge V))
      rw [mem_insert,mem_singleton] at k
      exact k.elim (sep h s.a).symm t.f
    · rw [pair_comm z w]
      exact first _

theorem independent (h : Simple g) (nf : NoFan g) (c : Choice g p)
    (s : Quad g x y z w) (t : Quad g x y u v)
    (a : p (link s)) (b : p (link t)) (k : ({z,w} : Edge V) ≠ {u,v}) :
    Disjoint ({z,w} : Edge V) {u,v} := by
  have zu : z ≠ u := by
    rintro rfl
    exact k (by rw [rail h c s t a b])
  have wv : w ≠ v := by
    rintro rfl
    have hz := rail h c (s.rev h) (t.rev h)
      (by rw [reverse_link s h]; exact a) (by rw [reverse_link t h]; exact b)
    exact k (by rw [hz])
  have zv : z ≠ v := by
    intro e
    exact k (by rw [nf s t e,e,pair_comm v u])
  have wu : w ≠ u := by
    intro e
    exact k (by rw [← nf t s e.symm,e,pair_comm v u])
  rw [disjoint_left]
  intro d i j
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl
  · exact j.elim zu zv
  · exact j.elim wu wv

theorem from_edge (h : Simple g) {f : Edge V}
    (b : Step side p {x,y} f) (ne : f ≠ {x,y}) :
    ∃ z w, ∃ s : Quad g x y z w, p (link s) ∧ f = {z,w} := by
  obtain ⟨l,hl,el,fl⟩ := b
  obtain ⟨z,w,s,rfl⟩ := start h el
  change f ∈ ({{x,y},{z,w}} : Finset (Edge V)) at fl
  rw [mem_insert,mem_singleton] at fl
  exact ⟨z,w,s,hl,fl.resolve_left ne⟩

theorem match_class (h : Simple g) (nf : NoFan g) (c : Choice g p)
    {e f} (u : Together side p e f) (ne : e ≠ f) : Disjoint e f := by
  have short {a b} (v : Step side p a b) (d : b ≠ a) : Disjoint a b := by
    obtain ⟨x,y,_,rfl⟩ := live_side v.choose_spec.2.1
    obtain ⟨z,w,s,_,rfl⟩ := from_edge h v d
    rw [disjoint_left]
    intro r i j
    simp only [mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl
    · exact j.elim s.e (sep h s.d).symm
    · exact j.elim (sep h s.b) s.f
  obtain ⟨a,b,pa,pb,ea,fb,d,da,db⟩ := u.resolve_left ne
  by_cases de : d = e
  · subst d
    exact short ⟨b,pb,db,fb⟩ ne.symm
  by_cases df : d = f
  · subst d
    exact (short ⟨a,pa,da,ea⟩ ne).symm
  obtain ⟨x,y,_,rfl⟩ := live_side da
  obtain ⟨z,w,s,k,rfl⟩ := from_edge h (p := p) ⟨a,pa,da,ea⟩ (Ne.symm de)
  obtain ⟨u,v,t,l,rfl⟩ := from_edge h (p := p) ⟨b,pb,db,fb⟩ (Ne.symm df)
  exact independent h nf c s t k l ne

end Quartic
