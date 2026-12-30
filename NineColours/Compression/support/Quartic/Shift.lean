import Quartic.Guard
namespace Quartic.Fan
variable {V : Type} {g K : V → V → Prop} {x i j k l p r a b u v z t : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

structure Sparse (g : V → V → Prop) (x : V)  : Prop extends Hub g x where
  single : ∀ ⦃i p z t a b d⦄, g x i → Box g x i p z t → Box g x i a b d →
    b = z ∧ ((a = p ∧ d = t) ∨ (a = t ∧ d = p))

theorem Sparse.light (h : Sparse g x) (w : Route g x c P) (gi : g x i) : Light (mark P) i := by
  rintro p r ⟨z,t,a⟩ ⟨u,v,b⟩
  obtain ⟨rfl,⟨e,_⟩|⟨rfl,rfl⟩⟩ := h.single gi (w.box a) (w.box b)
  · exact e.symm
  exact (w.split a (w.rev (w.half b))).elim

theorem Sparse.out (h : Sparse g x) (gi : g x i) (e : Box g x i p z t) : ¬ g x z := by
  intro gz
  exact e.bv (h.corner gi gz e.au e.ab.1 (h.simple.2 _ _ e.bu.1) e.ab.2.2
    (h.simple.2 _ _ e.va.1) e.uv.1 e.va.2.1)

def extra (K : V → V → Prop) (a b u v : V) := K u v ∨ pairAt a b u v

theorem addPair (s : Simple g) (e : dropAt g x a b) (sy : ∀ ⦃u v⦄, K u v → K v u)
    (su : ∀ ⦃u v⦄, K u v → dropAt g x u v) (w : Proper K c) (m : Fin q)
    (ok : ∀ u v, K u v → u = a ∨ u = b → c u v = m → pairAt a b u v) :
    (∀ ⦃u v⦄, extra K a b u v → extra K a b v u) ∧
    (∀ ⦃u v⦄, extra K a b u v → dropAt g x u v) ∧ Proper (extra K a b) (edgeUpdate c a b m) := by
  have old {u v} (t' : K u v) (n : ¬pairAt a b u v) : edgeUpdate c a b m u v = c u v := if_neg n
  have put {u v} (y : pairAt a b u v) : edgeUpdate c a b m u v = m := if_pos y
  refine ⟨fun {_ _} t' => t'.imp (fun h => sy h) pairAt.rev,?_,?_,?_⟩
  · rintro u v (t'|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact su t'
    · exact e
    exact back s e
  · intro u v y
    by_cases h : pairAt a b u v
    · rw [put h,put h.rev]
    have k' := y.resolve_right h
    rw [old k' h,old (sy k') (fun o => h o.rev),w.sym k']
  intro u v t' y f eq
  by_cases h : pairAt a b u v <;> by_cases n : pairAt a b u t'
  · exact h.inj n
  · have r' := f.resolve_right n
    rw [put h,old r' n] at eq
    exact (n (ok _ _ r' h.un eq.symm)).elim
  · have r' := y.resolve_right h
    rw [old r' h,put n] at eq
    exact (h (ok _ _ r' n.un eq)).elim
  have e1 := y.resolve_right h
  have e2 := f.resolve_right n
  rw [old e1 h,old e2 n] at eq
  exact w.inj e1 e2 eq

def Clear (K : V → V → Prop) (c : V → V → Fin q) (a b : V) (m : Fin q) :=
  ∀ u v, K u v → u = a ∨ u = b → c u v ≠ m

def changed (K : V → V → Prop) (i t p z : V) :=
  extra (extra (dropAt K i) i t) p z

theorem shift (h : Sparse g x) (w : Guard g x K c) (gi : g x i) (e : Box g x i p z t)
    (m : Fin q) (clear : Clear K c i t m)
    (ok : (K p z ∧ c p z = m) ∨ (¬ K p z ∧ Clear K c p z m)) :
    ∃ C : V → V → Fin q, Guard g x (changed K i t p z) C := by
  let U := dropAt K i
  let W := extra U i t
  let f := edgeUpdate c i t m
  let D := edgeUpdate f p z m
  have sk : Simple K := ⟨fun _ d => h.simple.1 _ (w.sub d).1,fun _ _ o => w.sym o⟩
  have it := back h.simple e.va
  have pt : p ≠ t := e.bv
  have pi : p ≠ i := away h.simple e.ab.1
  have zt : z ≠ t := (away h.simple e.uv.1).symm
  have zi : z ≠ i := e.au.symm
  have o {a b} (y : a = p ∨ a = z) : ¬ pairAt i t a b := by
    intro m'
    rcases y with rfl|rfl
    · exact m'.un.elim pi pt
    exact m'.un.elim zi zt
  obtain ⟨sy,su,prop⟩ := addPair (K:=U) (c:=c) h.simple it (fun {_ _} => back sk)
    (fun {_ _} u => w.sub u.1)
    ⟨fun u => w.proper.sym u.1,fun u v => w.proper.inj u.1 v.1⟩ m
    (fun a b u y n => (clear a b u.1 y n).elim)
  obtain ⟨sy',su',prop'⟩ := addPair (K:=W) (c:=f) h.simple e.bu sy su prop m (by
    intro a b r y n
    have g' := (r.resolve_right (o y)).1
    have f' : c a b = m := (show f a b = c a b from if_neg (o y)).symm.trans n
    rcases ok with ⟨k',a'⟩|k'
    · rcases y with rfl|rfl
      · exact .inl ⟨rfl,w.proper.inj g' k' (f'.trans a'.symm)⟩
      exact .inr ⟨w.proper.inj g' (w.sym k') (f'.trans (a'.symm.trans (w.proper.sym k'))),rfl⟩
    exact (k'.2 _ _ g' y f').elim)
  have stay {a b} (k' : K a b) (l' : a ≠ i) (r' : b ≠ i) :
      changed K i t p z a b ∧ D a b = c a b := by
    have old : f a b = c a b := if_neg (by
      rintro (⟨l,_⟩|⟨l,_⟩)
      · exact l' l
      exact r' l)
    refine ⟨.inl (.inl ⟨k',l',r'⟩),?_⟩
    by_cases n : pairAt p z a b
    · have d' : D a b = m := if_pos n
      rcases ok with ⟨_,e'⟩|free
      · rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact d'.trans e'.symm
        exact d'.trans (e'.symm.trans (w.proper.sym (w.sym k')))
      rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (free.1 k').elim
      exact (free.1 (w.sym k')).elim
    exact (show D a b = f a b from if_neg n).trans old
  let hit := fun a b u v => changed K i t p z a b ∧ changed K i t p z u v ∧ D a b = D u v
  have rot {a b u v} (r : hit a b u v) : hit u v a b := ⟨r.2.1,r.1,r.2.2.symm⟩
  have atI {b u v} (r : Box g x i b u v) : hit i b u v ∨ hit b u v i := by
    have it' : changed K i t p z i t := .inl (.inr (.inl ⟨rfl,rfl⟩))
    have pz : changed K i t p z p z := .inr (.inl ⟨rfl,rfl⟩)
    have itc : D i t = m := by
      by_cases z' : pairAt p z i t
      · exact if_pos z'
      exact (show D i t = f i t from if_neg z').trans (if_pos (Or.inl ⟨rfl,rfl⟩))
    have pzc : D p z = m := if_pos (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.single gi e r
    · exact .inr ⟨pz,sy' it',pzc.trans (itc.symm.trans (prop'.sym it'))⟩
    exact .inl ⟨it',sy' pz,itc.trans (pzc.symm.trans (prop'.sym pz))⟩
  refine ⟨D,prop',sy',su',?_⟩
  intro a b u v r
  change hit a b u v ∨ hit b u v a
  by_cases l : a = i
  · subst a;exact atI r
  by_cases n : b = i
  · subst b;exact (atI r.rot).elim Or.inr (fun t' => .inl (rot t'))
  by_cases y : u = i
  · subst u;exact (atI r.rot.rot).imp rot rot
  by_cases f' : v = i
  · subst v;exact (atI r.rot.rot.rot).elim (fun t' => .inr (rot t')) Or.inl
  rcases w.witness r with ⟨g1,g2,k'⟩|⟨g1,g2,k'⟩
  · obtain ⟨s1,c1⟩ := stay g1 l n
    obtain ⟨s2,c2⟩ := stay g2 y f'
    exact .inl ⟨s1,s2,c1.trans (k'.trans c2.symm)⟩
  obtain ⟨s1,c1⟩ := stay g1 n y
  obtain ⟨s2,c2⟩ := stay g2 f' l
  exact .inr ⟨s1,s2,c1.trans (k'.trans c2.symm)⟩

end Quartic.Fan
