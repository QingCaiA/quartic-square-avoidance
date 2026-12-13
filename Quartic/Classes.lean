import Quartic.Transversal

namespace Quartic
open Finset
variable {E X : Type} {r : X → Finset E} {p : X → Prop}

def Over (r : X → Finset E) (x y : X) := ∃ e, e ∈ r x ∧ e ∈ r y

theorem Over.sym {x y} (h : Over r x y) : Over r y x := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u,b,a⟩

theorem Sparse.fork (h : Sparse r p) {x y z : X} (a : p x) (b : p y) (c : p z)
    (u : Over r x y) (v : Over r x z) : x = y ∨ x = z ∨ y = z := by
  by_cases e : x = y
  · exact Or.inl e
  by_cases f : x = z
  · exact Or.inr (Or.inl f)
  exact Or.inr (Or.inr (h _ _ _ a b c ⟨e,u⟩ ⟨f,v⟩))

theorem Sparse.join (h : Sparse r p) {x y z : X} (a : p x) (b : p y) (c : p z)
    (u : Over r x y) (v : Over r y z) : Over r x z := by
  rcases h.fork b a c u.sym v with e|e|e
  · exact e ▸ v
  · exact e ▸ u
  · subst z
    obtain ⟨t,f,_⟩ := u
    exact ⟨t,f,f⟩

def Together (r : X → Finset E) (p : X → Prop) (e f : E) :=
  e = f ∨ ∃ x y, p x ∧ p y ∧ e ∈ r x ∧ f ∈ r y ∧ Over r x y

theorem Together.sym {e f} (h : Together r p e f) : Together r p f e := by
  rcases h with h|⟨x,y,a,b,u,v,w⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨y,x,b,a,v,u,w.sym⟩

theorem Together.trans (s : Sparse r p) {e f d}
    (h : Together r p e f) (k : Together r p f d) : Together r p e d := by
  rcases h with h|⟨x,y,a,b,u,v,w⟩
  · exact h.symm ▸ k
  rcases k with k|⟨l,m,c,g,i,j,t⟩
  · exact Or.inr ⟨x,y,a,b,u,k ▸ v,w⟩
  exact Or.inr ⟨x,m,a,g,u,j,s.join a c g (s.join a b c w ⟨f,v,i⟩) t⟩

noncomputable def bag [Fintype E] (r : X → Finset E) (p : X → Prop) (e : E) : Finset E :=
  by classical exact univ.filter (Together r p e)

variable [Fintype E]

theorem inside {e f} : f ∈ bag r p e ↔ Together r p e f := by
  classical
  simp [bag]

theorem self (e) : e ∈ bag r p e := inside.mpr (Or.inl rfl)

theorem same (s : Sparse r p) {e f} (h : Together r p e f) : bag r p e = bag r p f := by
  ext z
  rw [inside,inside]
  exact ⟨Together.trans s h.sym,Together.trans s h⟩

def Step (r : X → Finset E) (p : X → Prop) (a b : E) :=
  ∃ x, p x ∧ a ∈ r x ∧ b ∈ r x

omit [Fintype E] in
theorem Step.join {a b} (h : Step r p a b) : Together r p a b := by
  obtain ⟨x,hx,ha,hb⟩ := h
  exact Or.inr ⟨x,x,hx,hx,ha,hb,a,ha,ha⟩

/-- Every class has a centre and at most two further members, each linked
directly to the centre. -/
theorem centre (s : Sparse r p) (size : ∀ x, (r x).card = 2) (e : E) :
    ∃ a, a ∈ bag r p e ∧ (bag r p e).card ≤ 3 ∧
    ∀ b ∈ bag r p e, b ≠ a → Step r p a b := by
  classical
  by_cases h : ∃ x, p x ∧ e ∈ r x
  · obtain ⟨x,hx,ex⟩ := h
    have reach {b} (hb : b ∈ bag r p e) : ∃ y, p y ∧ b ∈ r y ∧ Over r x y := by
      rcases inside.mp hb with h|⟨u,v,hu,hv,eu,bv,w⟩
      · exact ⟨x,hx,h ▸ ex,e,ex,ex⟩
      exact ⟨v,hv,bv,s.join hx hu hv ⟨e,ex,eu⟩ w⟩
    by_cases k : ∃ y, p y ∧ Meet r x y
    · obtain ⟨y,hy,d,a,ax,ay⟩ := k
      have sub : bag r p e ⊆ r x ∪ r y := by
        intro b hb
        obtain ⟨z,hz,bz,w⟩ := reach hb
        rcases (s.fork hx hy hz ⟨a,ax,ay⟩ w).resolve_left d with eq|eq
        · exact mem_union_left _ (eq.symm ▸ bz)
        · exact mem_union_right _ (eq.symm ▸ bz)
      refine ⟨a,inside.mpr (Step.join ⟨x,hx,ex,ax⟩),le_trans (card_le_card sub) ?_,?_⟩
      · have pos := card_pos.mpr (show (r x ∩ r y).Nonempty from ⟨a,mem_inter.mpr ⟨ax,ay⟩⟩)
        have hc := card_union_add_card_inter (r x) (r y)
        rw [size,size] at hc
        omega
      · intro b hb _
        rcases mem_union.mp (sub hb) with u|u
        · exact ⟨x,hx,ax,u⟩
        · exact ⟨y,hy,ay,u⟩
    have sub : bag r p e ⊆ r x := by
      intro b hb
      obtain ⟨y,hy,by',w⟩ := reach hb
      by_cases eq : x = y
      · exact eq.symm ▸ by'
      exact (k ⟨y,hy,eq,w⟩).elim
    exact ⟨e,self _,le_trans (card_le_card sub) (by rw [size]; decide),
      fun b hb _ => ⟨x,hx,ex,sub hb⟩⟩
  have sub : bag r p e ⊆ {e} := by
    intro b hb
    rcases inside.mp hb with eq|⟨x,_,hx,_,ex,_⟩
    · exact mem_singleton.mpr eq.symm
    · exact (h ⟨x,hx,ex⟩).elim
  exact ⟨e,self _,le_trans (card_le_card sub) (by simp),
    fun _ hb ne => (ne (mem_singleton.mp (sub hb))).elim⟩

end Quartic
