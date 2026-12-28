import Quartic.SixResult
namespace Quartic.Six
open Finset B1 Neon Triple
variable {V : Type} {g : V → V → Prop} {p x y z a b : V} {S : Finset V}

def scope (g : V → V → Prop) (S : Finset V) (x y : V) := x ∈ S ∧ y ∈ S ∧ g x y

def Local (g : V → V → Prop) (k : ℕ) :=
  ∀ S : Finset V, S.card ≤ k → Avoidable (scope g S)

theorem shrink {q : ℕ} {u : V → V → Prop} (inc : ∀ ⦃x y⦄, g x y → u x y)
    (h : Free u q) : Free g q := by
  obtain ⟨c,p,t⟩ := h
  exact ⟨c,⟨fun {_ _} i => p.sym (inc i),fun {_ _ _} i j => p.inj (inc i) (inc j)⟩,
    fun _ _ _ _ i j k l => t (inc i) (inc j) (inc k) (inc l)⟩

theorem restrict (av : Avoidable g) (k : ℕ) : Local g k := by
  obtain ⟨C,c,h,t⟩ := av
  exact fun S _ => ⟨C,c,⟨fun {_ _} i => h.sym i.2.2,fun {_ _ _} i j => h.inj i.2.2 j.2.2⟩,
    fun _ _ _ _ i j k l => t i.2.2 j.2.2 k.2.2 l.2.2⟩

theorem scopeSimple (s : Simple g) (S : Finset V) : Simple (scope g S) :=
  ⟨fun _ i => s.1 _ i.2.2,fun _ _ i => ⟨i.2.1,i.1,s.2 _ _ i.2.2⟩⟩

theorem localAligned [Fintype V] (s : Simple g) (d : AtMost g 4) (l : Local g 9) :
    Aligned g := by
  classical
  let N (v : V) := univ.filter (g v)
  have nb (v) : (N v).card ≤ 4 := d _ _ (fun _ i => (mem_filter.mp i).2)
  have m {v u} (i : g v u) : u ∈ N v := mem_filter.mpr ⟨mem_univ _,i⟩
  constructor
  · intro x y ne T k
    let B := insert x (insert y (N x))
    have small : B.card ≤ 9 := by
      have := nb x
      exact le_trans (card_insert_le _ _) (by have := card_insert_le y (N x); omega)
    apply columns (scopeSimple s B) (l B small) ne
    intro a i
    obtain ⟨u,v⟩ := k a i
    exact ⟨⟨by simp [B],by simp [B,m u],u⟩,by simp [B],by simp [B,m u],v⟩
  intro x y z a h k e
  let B := insert x (insert y (insert z (N x)))
  have small : B.card ≤ 9 := by
    have := nb x
    have := card_insert_le z (N x)
    have := card_insert_le y (insert z (N x))
    exact le_trans (card_insert_le _ _) (by omega)
  have dd : AtMost (scope g B) 4 := fun _ T t => d _ T (fun _ i => (t _ i).2.2)
  have both {v w} (u : v ∈ B) (j : Common g x v w) : Common (scope g B) x v w :=
    ⟨⟨by simp [B],by simp [B,m j.1],j.1⟩,u,by simp [B,m j.1],j.2⟩
  have get {v} (u : v ∈ B) (j : Rich g x v) : Rich (scope g B) x v := by
    obtain ⟨k,a,b,c,i,l,n,t,o,f⟩ := j
    exact ⟨k,_,_,_,both u i,both u l,both u n,t,o,f⟩
  have w := (aligns ⟨scopeSimple s B,dd,l B small⟩).2 (get (by simp [B]) h)
    (get (by simp [B]) k) (both (by simp [B]) e)
  exact ⟨w.1.2.2,w.2.2.2⟩

namespace Rows
variable {r : Six.Rows g p}

theorem localCarry (i : r.End x) (j : r.Inside x a) (o : r.Outer a b) :
    ∃ T : Finset V, T.card ≤ 3 ∧ ∀ S : Finset V, p ∈ S → a ∈ S → b ∈ S → T ⊆ S →
      ∀ (C : Type) (c : V → V → C), Proper (scope g S) c → Safe (scope g S) c →
      ∃ y, scope g S p y ∧ r.C y = r.C x ∧ c a b = c p y := by
  classical
  obtain ⟨y,d,e⟩ := r.mate (r.regLive i.1)
  obtain ⟨u,n,m⟩ := r.mate (r.regLive j.rev.1)
  have k : r.Inside x u := ⟨i.1,m.symm.trans j.2⟩
  have xp : x ≠ b := fun l => o.2 ((congrArg r.C l.symm).trans j.rev.2)
  have yp : y ≠ b := fun l => o.2 ((congrArg r.C l.symm).trans (e.symm.trans j.rev.2))
  refine ⟨{x,y,u},(card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1),?_⟩
  intro S cp ca cb sub C c h t
  have cx := sub (show x ∈ ({x,y,u} : Finset V) by simp)
  have cy := sub (show y ∈ ({x,y,u} : Finset V) by simp)
  have cu := sub (show u ∈ ({x,y,u} : Finset V) by simp)
  have check {w} (l : w ∈ r.C x) (q : w ∈ S) : Common (scope g S) x y w :=
    ⟨⟨cx,q,r.edge l⟩,cy,q,r.edge (e ▸ l : w ∈ r.C y)⟩
  have s := scopeSimple r.v.s S
  rcases transport s h t n d xp yp (r.regLive j.rev.1) (r.regLive k.rev.1)
    (check j.mem ca) (check k.mem cu) (check i.2 cp)
    ⟨⟨ca,cb,r.edge o.1⟩,cu,cb,r.edge (m ▸ o.1 : b ∈ r.C u)⟩ with w|w
  · exact ⟨x,s.2 _ _ (check i.2 cp).1,rfl,w⟩
  exact ⟨y,s.2 _ _ (check i.2 cp).2,e.symm,w⟩

variable [DecidableEq V]
theorem localEnds (l : Local g 9) (e : r.Ends x z) :
    r.U x ≠ r.U z ∧ ¬r.Adj (r.U x) (r.U z) := by
  constructor
  · intro w
    have i : r.Inside x z := ⟨e.first.1,(r.inU w.symm).resolve_left e.diff.symm⟩
    obtain ⟨T,d,q⟩ := localCarry e.first i (r.pOuter e.last.2)
    let S := insert p (insert z T)
    have u : S.card ≤ 9 := (card_insert_le _ _).trans (by have := card_insert_le z T; omega)
    obtain ⟨C,c,h,t⟩ := l _ u
    have sp : p ∈ S := by simp [S]
    have sz : z ∈ S := by simp [S]
    obtain ⟨a,a1,a2,j⟩ := q _ sp sz sp (fun _ m => by simp [S,m]) C c h t
    have o : scope g S z p := ⟨sz,sp,r.edge e.last.2⟩
    have k := h.inj ((scopeSimple r.v.s S).2 _ _ o) a1 ((h.sym o).symm.trans j)
    exact e.diff (a2.symm.trans (congrArg r.C k.symm))
  rintro ⟨a,b,_,nb,o,ea,eb⟩
  obtain ⟨u,w,m⟩ := r.outerPin o (r.regLive nb)
  have hu : r.Inside x u := endSide e.first m.1 m.flip.live ((r.sameU w).trans ea)
  have hb : r.Inside z b := endSide e.last m.flip.1 m.live eb
  obtain ⟨T,d,q⟩ := localCarry e.first hu m.1
  obtain ⟨R,k,j⟩ := localCarry e.last hb m.flip.1
  let S := insert p (insert u (insert b (T ∪ R)))
  have size : S.card ≤ 9 := by
    have := card_union_le T R
    have := card_insert_le b (T ∪ R)
    have := card_insert_le u (insert b (T ∪ R))
    exact (card_insert_le _ _).trans (by omega)
  obtain ⟨C,c,h,t⟩ := l _ size
  have sp : p ∈ S := by simp [S]
  have su : u ∈ S := by simp [S]
  have sb : b ∈ S := by simp [S]
  obtain ⟨i,i1,i2,ei⟩ := q _ sp su sb (fun _ m => by simp [S,m]) C c h t
  obtain ⟨v,v1,v2,ev⟩ := j _ sp sb su (fun _ m => by simp [S,m]) C c h t
  have edge : scope g S u b := ⟨su,sb,r.edge m.1.1⟩
  have eq := h.inj i1 v1 (ei.symm.trans ((h.sym edge).trans ev))
  exact e.diff (i2.symm.trans ((congrArg r.C eq).trans v2))

end Rows

theorem nine [Fintype V] (s : Simple g) (d : AtMost g 4) (one : ∀ x, Poor g x ↔ x = p) :
    Local g 9 ↔ Free g 6 := by
  classical
  exact ⟨fun l => sufficient s d one (localAligned s d l) (fun _ _ _ e => Rows.localEnds l e),
    fun h => restrict h.possible _⟩

end Quartic.Six

