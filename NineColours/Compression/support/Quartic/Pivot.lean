import Quartic.Shift
namespace Quartic.Fan
open Finset
variable {V : Type} {g K : V → V → Prop} {x i j k l p r a b u v z t y w : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

theorem exhaust (d : AtMost g 4) (a1 : g x i) (a2 : g x j) (a3 : g x k) (a4 : g x l)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (m : g x a) : a = i ∨ a = j ∨ a = k ∨ a = l := by
  classical
  by_contra! h
  have := d x {a,i,j,k,l} (by
    intro v v'
    simp only [mem_insert,mem_singleton] at v'
    rcases v' with rfl|rfl|rfl|rfl|rfl <;> assumption)
  simp [card_insert_of_not_mem,ij,ik,il,jk,jl,kl,h.1,h.2.1,h.2.2.1,h.2.2.2] at this

structure Twins (g : V → V → Prop) (x : V) (K : V → V → Prop) (i j p k l r : V) : Prop where
  fst : Double g x K i j p
  snd : Double g x K k l r
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l

theorem Twins.rev (m : Twins g x K i j p k l r) : Twins g x K j i p k l r :=
  ⟨m.fst.rev,m.snd,m.jk,m.jl,m.ik,m.il⟩

theorem Twins.list (m : Twins g x K i j p k l r) (d : AtMost g 4)
    (s : g x a) : a = i ∨ a = j ∨ a = k ∨ a = l :=
  exhaust d m.fst.1.left m.fst.1.right m.snd.1.left m.snd.1.right
    m.fst.1.ne m.ik m.il m.jk m.jl m.snd.1.ne s

theorem Twins.off (m : Twins g x K i j p k l r) (h : Hub g x) (ai : g i t)
    (nt : t ≠ x) : t ≠ r := by
  intro eq
  subst t
  exact m.snd.1.ne (h.other nt m.fst.1.left ai m.snd.1.left m.snd.1.first
    m.snd.1.right m.snd.1.second m.ik m.il)

theorem changed_old (h : Sparse g x) (e : Box g x i p z t) (gi : g x i)
    (ga : g x a) (n : a ≠ i) (o : changed K i t p z a b) : K a b := by
  rcases o with ((d|⟨u,_⟩|⟨_,u⟩)|⟨u,_⟩|⟨_,u⟩)
  · exact d.1
  · exact (n u).elim
  · exact (h.tri gi ga (u.symm ▸ h.simple.2 _ _ e.va.1)).elim
  · exact (h.tri gi ga (u.symm ▸ e.ab.1)).elim
  exact (h.out gi e (u ▸ ga)).elim

theorem shifted_one [Fintype V] (h : Sparse g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (m : Twins g x K i j p k l r) (light : ∀ a, g x a → Light K a)
    (e : Box g x i p z t) (y' : Guard g x (changed K i t p z) c) : Free g q := by
  have gi := m.fst.1.left
  have ti := h.simple.2 _ _ e.va.1
  have rt := m.off h.toHub ti e.va.2.1
  have sub : ∀ ⦃a b⦄, g x a → a ≠ i → changed K i t p z a b → K a b :=
    fun {_ _} => changed_old h e gi
  have rin : r ≠ i := fun z' => h.sep m.snd.1 (z'.symm ▸ gi)
  have sec : Double g x (changed K i t p z) k l r :=
    ⟨m.snd.1,.inl (.inl ⟨m.snd.2.1,m.ik.symm,rin⟩),.inl (.inl ⟨m.snd.2.2,m.il.symm,rin⟩)⟩
  have atI {u} (f : changed K i t p z i u) : u = t := by
    rcases f with ((d|⟨_,s⟩|⟨_,s⟩)|⟨s,_⟩|⟨_,s⟩)
    · exact (d.2.1 rfl).elim
    · exact s
    · exact ((away h.simple e.va.1) s).elim
    · exact ((away h.simple e.ab.1) s.symm).elim
    exact (e.au s).elim
  have noI {b u} (o : Double g x (changed K i t p z) i b u) : False := by
    have hu := atI o.2.1
    subst u
    have kb := sub o.1.right o.1.ne.symm o.2.2
    have li := light b o.1.right
    rcases m.list deg o.1.right with eq|eq|eq|eq
    · exact o.1.ne eq.symm
    · subst b;exact e.bv (li m.fst.2.2 kb)
    · subst b;exact rt (li kb m.snd.2.1)
    subst b;exact rt (li kb m.snd.2.2)
  have sl (a) (g' : g x a) (n : a ≠ i) : Light (changed K i t p z) a :=
    fun {_ _} f s => light a g' (sub g' n f) (sub g' n s)
  apply one h.toHub deg hq y' sec (sl k m.snd.1.left m.ik.symm)
  intro a b u o
  have na : a ≠ i := by rintro rfl;exact noI o
  have nb : b ≠ i := by rintro rfl;exact noI o.rev
  have noJ {v w'} (d' : Double g x (changed K i t p z) j v w') (n : v ≠ i) : False :=
    n (m.fst.rev.unique h.toHub (light j m.fst.1.right) d'.1
      (sub d'.1.left m.fst.1.ne.symm d'.2.1)).1
  rcases m.list deg o.1.left with eq|eq|eq|eq
  · exact (na eq).elim
  · subst a;exact (noJ o nb).elim
  · exact .inl eq
  subst a
  exact .inr (sec.rev.unique h.toHub (sl l m.snd.1.right m.il.symm) o.1 o.2.1).1

theorem move [Fintype V] (h : Sparse g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (s : Route g x c P) (m : Twins g x (mark P) i j p k l r)
    (e : Box g x i p z t) (ok : mark P p z → Clear (mark P) c i t (c p z)) :
    Free g q := by
  let K := mark P
  have win (v : Fin q) (u : Clear K c i t v) (y' : (K p z ∧ c p z = v) ∨ (¬ K p z ∧ Clear K c p z v)) :
      Free g q := by
    obtain ⟨_,d⟩ := shift h s.kept.guard m.fst.1.left e v u y'
    exact shifted_one h deg hq m (fun _ => h.light s) e d
  by_cases n : K p z
  · exact win _ (ok n) (.inl ⟨n,rfl⟩)
  classical
  let F (a) := (univ.filter (g a)).image (c a)
  have lim (a) : (F a).card ≤ 4 := card_image_le.trans (deg a _ fun _ y' => (mem_filter.mp y').2)
  let L := (F i ∪ F t) ∪ (F p ∪ F z)
  have room : L.card ≤ 16 := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (lim i) (lim t)))
    ((card_union_le _ _).trans (Nat.add_le_add (lim p) (lim z))))
  obtain ⟨v,y'⟩ : ∃ v, v ∉ L := by
    by_contra! no
    have := card_le_card (show (univ : Finset (Fin q)) ⊆ L from fun u _ => no u)
    rw [card_univ,Fintype.card_fin] at this;omega
  have clear {a b} (ss : F a ∪ F b ⊆ L) : Clear K c a b v := by
    intro u j' e' y eq
    have cu : v ∈ F u := mem_image.mpr ⟨j',mem_filter.mpr
      ⟨mem_univ _,(s.kept.sub e').1⟩,eq⟩
    rcases y with rfl|rfl
    · exact y' (ss (mem_union_left _ cu))
    exact y' (ss (mem_union_right _ cu))
  exact win v (clear subset_union_left) (.inr ⟨n,clear subset_union_right⟩)

end Quartic.Fan
