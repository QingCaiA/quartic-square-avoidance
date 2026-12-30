import Quartic.Fill
namespace Quartic.Fan
variable {V : Type} {g K : V → V → Prop} {x i j p r a b u v : V} {q : ℕ}
  {c : V → V → Fin q} {A : V → Prop} {d : V → Fin q}

structure Guard (g : V → V → Prop) (x : V) (K : V → V → Prop) (c : V → V → Fin q) : Prop where
  proper : Proper K c
  sym : ∀ ⦃a b⦄, K a b → K b a
  sub : ∀ ⦃a b⦄, K a b → dropAt g x a b
  witness : ∀ ⦃a b u v⦄, Box g x a b u v →
    (K a b ∧ K u v ∧ c a b = c u v) ∨ (K b u ∧ K v a ∧ c b u = c v a)

theorem Kept.guard (k : Kept g x c K) : Guard g x K c :=
  ⟨⟨fun e => k.proper.sym (k.sub e),fun e t => k.proper.inj (k.sub e) (k.sub t)⟩,k.sym,k.sub,
    fun {_ _ _ _} w => k.witness w.ab w.bu w.uv w.va w.au w.bv⟩

structure Pins (g : V → V → Prop) (x : V) (K : V → V → Prop)
    (c : V → V → Fin q) (A : V → Prop) (d : V → Fin q) : Prop where
  diff : ∀ ⦃i j⦄, g x i → g x j → A i → A j → d i = d j → i = j
  source : ∀ ⦃i⦄, g x i → A i → ∃ j p, g x j ∧ K j p ∧ d i = c j p
  avoid : Allowed K c A d
  cover : ∀ ⦃i j p⦄, Wing g x i j p →
    (¬A i ∧ ¬K j p) ∨ (¬A j ∧ ¬K i p) ∨
    (A i ∧ K j p ∧ d i = c j p) ∨ (A j ∧ K i p ∧ d j = c i p)

theorem pins [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q) (z : Guard g x K c)
    (rdy : Pins g x K c A d) :
    ∃ C : V → V → Fin q, Proper g C ∧ Safe g C ∧ ∀ a b, K a b → C a b = c a b := by
  have s : Simple (dropAt g x) := ⟨fun v t => h.simple.1 v t.1,fun _ _ => back h.simple⟩
  have small : AtMost (dropAt g x) 4 := fun v S k => deg v S fun u t => (k u t).1
  obtain ⟨b,w,l,e⟩ := fill s small hq z.sym z.proper z.sub rdy.avoid
  have keep : Kept g x b K := by
    refine ⟨w,z.sym,z.sub,?_⟩
    intro i j u v t m n o r f
    rcases z.witness ⟨t,m,n,o,r,f⟩ with ⟨g1,g2,y⟩|⟨g1,g2,y⟩
    · exact .inl ⟨g1,g2,(e _ _ g1).trans (y.trans (e _ _ g2).symm)⟩
    exact .inr ⟨g1,g2,(e _ _ g1).trans (y.trans (e _ _ g2).symm)⟩
  have ready : Ready g x b K A d := by
    refine ⟨rdy.diff,?_,fun {_ _} _ a k => l a k,?_⟩
    · intro i t r
      obtain ⟨j,p,m,n,f⟩ := rdy.source t r
      exact ⟨j,p,m,z.sub n,f.trans (e _ _ n).symm⟩
    intro i j p t
    rcases rdy.cover t with y|y|⟨y,k,f⟩|⟨y,k,f⟩
    · exact .inl y
    · exact .inr (.inl y)
    · exact .inr (.inr (.inl ⟨y,k,f.trans (e _ _ k).symm⟩))
    exact .inr (.inr (.inr ⟨y,k,f.trans (e _ _ k).symm⟩))
  obtain ⟨C,y,t,o⟩ := extend h deg hq keep ready
  exact ⟨C,y,t,fun a r k => (o a r k).trans (e a r k)⟩

def Double (g : V → V → Prop) (x : V) (K : V → V → Prop) (i j p : V) :=
  Wing g x i j p ∧ K i p ∧ K j p

theorem Double.rev (m : Double g x K i j p) : Double g x K j i p :=
  ⟨m.1.rev,m.2.2,m.2.1⟩

def Light (K : V → V → Prop) (i : V) := ∀ ⦃p r⦄, K i p → K i r → p = r

theorem Double.unique (h : Hub g x) (m : Double g x K i j p) (l : Light K i)
    (w : Wing g x i a r) (k : K i r) : a = j ∧ r = p := by
  have eq := l k m.2.1
  subst r
  exact ⟨h.other w.out w.left w.first w.right w.second m.1.right m.1.second w.ne m.1.ne,rfl⟩

theorem zero [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (z : Guard g x K c) (no : ∀ i j p, ¬Double g x K i j p) : Free g q := by
  have plan : Pins g x K c (fun _ => False) (c x) := by
    refine ⟨fun {_ _} _ _ t => t.elim,fun {_} _ t => t.elim,fun {_ _} t => t.elim,?_⟩
    intro i j p w
    by_cases n : K j p
    · exact .inr (.inl ⟨id,fun t => no i j p ⟨w,t,n⟩⟩)
    exact .inl ⟨id,n⟩
  obtain ⟨_,w,t,_⟩ := pins h deg hq z plan
  exact ⟨_,w,t⟩

theorem one [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (z : Guard g x K c) (m : Double g x K i j p) (l : Light K i)
    (no : ∀ a b r, Double g x K a b r → a = i ∨ b = i) : Free g q := by
  have plan : Pins g x K c (· = i) (fun _ => c j p) := by
    refine ⟨fun {_ _} _ _ y t _ => y.trans t.symm,fun {_} _ _ =>
      ⟨j,p,m.1.right,m.2.2,rfl⟩,?_,?_⟩
    · intro a b eq k
      subst a
      have := l k m.2.1
      subst b
      intro f
      exact m.1.ne (z.proper.inj (z.sym m.2.1) (z.sym m.2.2)
        ((z.proper.sym (z.sym m.2.1)).trans (f.symm.trans (z.proper.sym m.2.2))))
    intro a b r w
    by_cases u : a = i
    · subst a
      by_cases n : K i r
      · obtain ⟨rfl,rfl⟩ := m.unique h l w n
        exact .inr (.inr (.inl ⟨rfl,m.2.2,rfl⟩))
      exact .inr (.inl ⟨w.ne.symm,n⟩)
    by_cases v : b = i
    · subst b
      by_cases n : K i r
      · obtain ⟨rfl,rfl⟩ := m.unique h l w.rev n
        exact .inr (.inr (.inr ⟨rfl,m.2.2,rfl⟩))
      exact .inl ⟨w.ne,n⟩
    by_cases n : K b r
    · exact .inr (.inl ⟨v,fun k => (no a b r ⟨w,k,n⟩).elim u v⟩)
    exact .inl ⟨u,n⟩
  obtain ⟨_,w,t,_⟩ := pins h deg hq z plan
  exact ⟨_,w,t⟩

end Quartic.Fan
