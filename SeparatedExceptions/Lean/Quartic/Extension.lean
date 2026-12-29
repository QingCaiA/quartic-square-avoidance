import Quartic.Thin
namespace Quartic
open Finset
variable {V C : Type} [DecidableEq V] [Fintype V] {g r : V → V → Prop}
  {q : ℕ} {T : Edge V → Edge V → Prop}

def Below (r g : V → V → Prop) := ∀ ⦃x y⦄, r x y → g x y

noncomputable def cell (T : Edge V → Edge V → Prop) (a : Edge V) :=
  by classical exact univ.filter (T a)

omit [DecidableEq V] in
theorem cell_mem {a b : Edge V} : b ∈ cell T a ↔ T a b := by classical simp [cell]

structure Peel (g r : V → V → Prop) (T : Edge V → Edge V → Prop) (q : ℕ) : Prop where
  base : Simple r
  sub : Below r g
  rel : Equivalence T
  apart : ∀ ⦃a b⦄, T a b → a ≠ b → Live g a ∧ ¬Live r a ∧ Disjoint a b
  cost : ∀ a, Live g a → ¬Live r a → ((cell T a).biUnion (rim g)).card < q
  cover : ∀ ⦃x y z w⦄, Quad g x y z w →
    Quad r x y z w ∨ T {x,y} {z,w} ∨ T {y,z} {w,x}

omit [Fintype V] in
theorem live_pair (h : Simple g) {x y} : Live g {x,y} ↔ g x y := by
  constructor
  · rintro ⟨a,b,k,e⟩
    have u : x ∈ ({a,b} : Edge V) := e ▸ mem_insert_self _ _
    have v : y ∈ ({a,b} : Edge V) := e ▸ (by simp : y ∈ ({x,y} : Edge V))
    have ne : x ≠ y := by
      have co := congrArg Finset.card e
      rw [card_pair (sep h k)] at co
      exact fun eq => by subst y; simp at co
    rw [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact (ne rfl).elim
    · exact k
    · exact h.2 _ _ k
    · exact (ne rfl).elim
  exact fun k => ⟨x,y,k,rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem proper_sets [DecidableEq V] (h : Simple g) {c : V → V → C} (p : Proper g c)
    {x y z w} (u : g x y) (v : g z w) (e : ({x,y} : Edge V) = {z,w}) : c x y = c z w := by
  have i : x ∈ ({z,w} : Edge V) := e ▸ mem_insert_self _ _
  have j : y ∈ ({z,w} : Edge V) := e ▸ (by simp : y ∈ ({x,y} : Edge V))
  rw [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact (h.1 _ u).elim
  · rfl
  · exact p.sym u
  · exact (h.1 _ u).elim

omit [Fintype V] in
theorem encode [Nonempty C] (h : Simple g) {c : V → V → C} (p : Proper g c) :
    ∃ f : Edge V → C, (∀ x y, g x y → f {x,y} = c x y) ∧
    ∀ a b, Live g a → Live g b → a ≠ b → ¬ Disjoint a b → f a ≠ f b := by
  classical
  have EX (e : Edge V) : ∃ v : C, ∀ x y, g x y → e = {x,y} → v = c x y := by
    by_cases l : Live g e
    · obtain ⟨a,b,k,rfl⟩ := l
      exact ⟨c a b,fun _ _ i eq => proper_sets h p k i eq⟩
    exact ⟨Classical.arbitrary _,fun x y i eq => (l ⟨x,y,i,eq⟩).elim⟩
  choose f hf using EX
  have onE (x y) (e : g x y) := hf _ _ _ e rfl
  refine ⟨f,onE,?_⟩
  intro a b la lb ne nd eq
  obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp nd
  have at_x {u} (l : Live g u) (i : x ∈ u) : ∃ y, g x y ∧ u = {x,y} := by
    obtain ⟨z,w,k,rfl⟩ := l
    rw [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact ⟨_,k,rfl⟩
    · exact ⟨_,h.2 _ _ k,pair_comm _ _⟩
  obtain ⟨y,ey,rfl⟩ := at_x la hx
  obtain ⟨z,ez,rfl⟩ := at_x lb kx
  rw [onE _ _ ey,onE _ _ ez] at eq
  exact ne (by rw [p.inj ey ez eq])

noncomputable def edges (g : V → V → Prop) := by classical exact univ.filter (Live g)
theorem ed {a} : a ∈ edges g ↔ Live g a := by classical simp [edges]

private theorem fill (u : Peel g r T q) (f : Edge V → Fin q)
    (pf : ∀ a b, Live r a → Live r b → a ≠ b → ¬ Disjoint a b → f a ≠ f b)
    (S : Finset (Edge V)) (live : ∀ b ∈ S, Live g b) :
    ∃ F : Edge V → Fin q, (∀ a b, T a b → F a = F b) ∧
      (∀ a, Live r a → F a = f a) ∧
      (∀ a ∈ S ∪ edges r, ∀ b ∈ S ∪ edges r, a ≠ b → ¬ Disjoint a b → F a ≠ F b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let F a := if Live r a then f a else f ∅
    refine ⟨F,?_,fun _ l => if_pos l,?_⟩
    case refine_2 =>
      simp only [empty_union,ed]
      intro a ha b hb ne nd
      simp only [F,if_pos ha,if_pos hb]
      exact pf a b ha hb ne nd
    intro a b t
    by_cases e : a = b
    · rw [e]
    simp only [F,if_neg (u.apart t e).2.1,if_neg (u.apart (u.rel.symm t) (Ne.symm e)).2.1]
  | @insert e S _ ih =>
    obtain ⟨w,k,t,v⟩ := ih (fun _ m => live _ (mem_insert_of_mem m))
    rw [insert_union]
    by_cases old : Live r e
    · rw [insert_eq_of_mem (mem_union_right S (ed.mpr old))]
      exact ⟨w,k,t,v⟩
    have all {b} (m : b ∈ insert e (S ∪ edges r)) : Live g b := by
      rcases mem_insert.mp m with rfl|m
      · exact live _ (mem_insert_self _ _)
      rcases mem_union.mp m with i|i
      · exact live _ (mem_insert_of_mem i)
      obtain ⟨x,y,k',rfl⟩ := ed.mp i
      exact ⟨x,y,u.sub k',rfl⟩
    let B := cell T e
    let N := B.biUnion (rim g)
    have lt : (N.image w).card < (univ : Finset (Fin q)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (u.cost _ (live e (mem_insert_self _ _)) old)
    have ns : ¬ (univ : Finset (Fin q)) ⊆ N.image w := fun z => (not_le_of_gt lt) (card_le_card z)
    obtain ⟨i,_,out⟩ := Finset.not_subset.mp ns
    let F (b : Edge V) := if b ∈ B then i else w b
    have eq {a b} (h : T a b) : a ∈ B ↔ b ∈ B :=
      ⟨fun ma => cell_mem.mpr (u.rel.trans (cell_mem.mp ma) h),
       fun mb => cell_mem.mpr (u.rel.trans (cell_mem.mp mb) (u.rel.symm h))⟩
    have keep {a} (m : a ∈ insert e (S ∪ edges r)) (no : a ∉ B) : a ∈ S ∪ edges r :=
      (mem_insert.mp m).resolve_left (fun r => no (r.symm ▸ cell_mem.mpr (u.rel.refl _)))
    have away {a b} (ma : a ∈ B) (mb : b ∈ insert e (S ∪ edges r)) (d : a ≠ b)
        (nd : ¬ Disjoint a b) : F a ≠ F b := by
      have nb : b ∉ B := fun m =>
        nd (u.apart (u.rel.trans (u.rel.symm (cell_mem.mp ma)) (cell_mem.mp m)) d).2.2
      have bn : b ∈ N := mem_biUnion.mpr ⟨a,ma,rim_mem.mpr ⟨all mb,d.symm,nd⟩⟩
      simp only [F,if_pos ma,if_neg nb]
      exact fun e => out (mem_image.mpr ⟨b,bn,e.symm⟩)
    refine ⟨F,?_,?_,?_⟩
    · intro a b z
      simp only [F,eq z,k a b z]
    · intro a la
      have no : a ∉ B := by
        intro ma
        by_cases z : a = e
        · exact old (z ▸ la)
        exact (u.apart (u.rel.symm (cell_mem.mp ma)) z).2.1 la
      exact (if_neg no).trans (t _ la)
    · intro a ha b hb ne nd
      by_cases za : a ∈ B
      · exact away za hb ne nd
      by_cases zb : b ∈ B
      · exact (away zb ha ne.symm (fun ds => nd ds.symm)).symm
      simp only [F,if_neg za,if_neg zb]
      exact v a (keep ha za) b (keep hb zb) ne nd

/-- Every prescribed avoiding colouring of the remainder extends. -/
theorem extend (sg : Simple g) (u : Peel g r T q) (hq : 0 < q)
    {c : V → V → Fin q} (p : Proper r c) (s : Safe r c) :
    ∃ f : V → V → Fin q, Proper g f ∧ Safe g f ∧ ∀ x y, r x y → f x y = c x y := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨w,ew,pw⟩ := encode u.base p
  obtain ⟨f,k,t,v⟩ := fill u w pw (edges g) (fun _ m => ed.mp m)
  have onE x y (e : r x y) : f {x,y} = c x y := (t _ ⟨x,y,e,rfl⟩).trans (ew _ _ e)
  have m {x y} (e : g x y) : ({x,y} : Edge V) ∈ edges g ∪ edges r :=
    mem_union_left _ (ed.mpr ⟨x,y,e,rfl⟩)
  refine ⟨fun x y => f {x,y},⟨?_,?_⟩,?_,onE⟩
  · intro x y _
    rw [pair_comm]
  · intro x y z a b eq
    have e : ({x,y} : Edge V) = {x,z} := Classical.byContradiction fun ne =>
      v _ (m a) _ (m b) ne (not_disjoint_iff.mpr ⟨x,by simp,by simp⟩) eq
    have i : y ∈ ({x,z} : Edge V) := e ▸ (by simp : y ∈ ({x,y} : Edge V))
    rw [mem_insert,mem_singleton] at i
    exact i.resolve_left (sep sg a).symm
  · intro x y z b a d j l ne nd
    rcases u.cover (show Quad g x y z b from ⟨a,d,j,l,ne,nd⟩) with e|e|e
    · change f {x,y} = f {z,b} ∨ f {y,z} = f {b,x}
      rw [onE _ _ e.a,onE _ _ e.b,onE _ _ e.c,onE _ _ e.d]
      exact s e.a e.b e.c e.d ne nd
    · exact Or.inl (k _ _ e)
    · exact Or.inr (k _ _ e)

omit [DecidableEq V] [Fintype V] in
theorem restrict (h : Below r g) {c : V → V → C} (p : Proper g c) (s : Safe g c) :
    Proper r c ∧ Safe r c :=
  ⟨⟨fun e => p.sym (h e),fun e f => p.inj (h e) (h f)⟩,
    fun {_ _ _ _} a b d e => s (h a) (h b) (h d) (h e)⟩

theorem peel_iff (sg : Simple g) (u : Peel g r T q) (hq : 0 < q) :
    Free g q ↔ Free r q := by
  constructor
  · rintro ⟨c,p,s⟩
    exact ⟨c,restrict u.sub p s⟩
  · rintro ⟨c,p,s⟩
    obtain ⟨a,b,d,_⟩ := extend sg u hq p s
    exact ⟨a,b,d⟩

end Quartic
