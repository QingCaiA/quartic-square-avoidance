import Quartic.Repaint
namespace Quartic.Patch
open Fan
variable {V : Type} {r g : V → V → Prop} {x i : V} {q : ℕ}

/-- Residual vertices whose incident edges may be reselected. -/
def Two (r : V → V → Prop) (i : V) :=
  ∀ ⦃a b c⦄, r i a → r i b → r i c → a ≠ b → a ≠ c → b = c

theorem atMostOne (s : Simple r) (u : Unique r) (d : Two r i) :
    Once r x i := by
  intro p z t a b w e f
  have ha := f.ab.1
  have hw := s.2 _ _ f.va.1
  have hp := e.ab.1
  have ht := s.2 _ _ e.va.1
  have zz {m n} (pm : r m b) (tn : r n b) (em : m = p) (en : n = t) : b = z := by
    subst m; subst n
    exact u e.bv (s.2 _ _ hp) (s.2 _ _ ht) pm tn e.bu.1 (s.2 _ _ e.uv.1) f.au e.au
  by_cases h : p = a
  · have k := d hp ht hw e.bv (h.symm ▸ f.bv)
    exact ⟨zz f.bu.1 (s.2 _ _ f.uv.1) h.symm k.symm,.inl ⟨h.symm,k.symm⟩⟩
  have k := d hp ht ha e.bv h
  have l := d ht hp hw e.bv.symm (k.symm ▸ f.bv)
  exact ⟨zz (s.2 _ _ f.uv.1) f.bu.1 l.symm k.symm,.inr ⟨k.symm,l.symm⟩⟩

/-- A protected set is a union of opposite equal pairs, at most one
edge at any exposed point of residual degree at most two. -/
theorem choose (s : Simple r) (u : Unique r) (off : ∀ a, ¬r x a)
    {c : V → V → Fin q} (p : Proper r c) (z : Safe r c) :
    ∃ K, Guard r x K c ∧ ∀ a, Two r a → Light K a := by
  have eq : dropAt r x = r := by
    funext a b
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,fun e => off b (e ▸ h),fun e => off a (e ▸ s.2 _ _ h)⟩⟩
  obtain ⟨P,h⟩ := select (x:=x) (c:=c) s (by rw [eq];exact p) (by rw [eq];exact z)
  exact ⟨mark P,h.kept.guard,fun _ d => (atMostOne s u d).light h⟩

abbrev Ref (V : Type) := (V × V) ⊕ ℕ

def contact (r : V → V → Prop) (e f : V × V) :=
  ∃ a b c, r a b ∧ r a c ∧ b ≠ c ∧ pairAt e.1 e.2 a b ∧ pairAt f.1 f.2 a c

theorem different {c : V → V → Fin q} (p : Proper r c) {e f : V × V} (h : contact r e f) :
    c e.1 e.2 ≠ c f.1 f.2 := by
  obtain ⟨a,b,d,u,v,n,w,y⟩ := h
  have copy {i j : V} {t : V × V} (h' : r i j) (w' : pairAt t.1 t.2 i j) :
      c i j = c t.1 t.2 := by
    rcases w' with ⟨il,jr⟩|⟨jl,ir⟩
    · rw [il,jr]
    rw [jl,ir] at h' ⊢;exact p.sym h'
  intro eq
  exact n (p.inj u v ((copy u w).trans (eq.trans (copy v y).symm)))

noncomputable def read (c : V → V → Fin q) : Ref V → Tone q :=
  Sum.elim (fun e => .inl (c e.1 e.2)) Sum.inr

/-- No colour values occur here. A name on the left is copied from the
indicated edge of r. Distinct names on the right are assigned locally. -/
structure Plan (g r K : V → V → Prop) (L : V → V → Ref V) (b : ℕ) : Prop where
  sym : ∀ ⦃u v⦄, g u v → L u v = L v u
  pin : ∀ ⦃u v⦄, K u v → ∃ e, L u v = .inl e ∧ pairAt e.1 e.2 u v
  fix : ∀ ⦃u v w e f⦄, g u v → g u w → v ≠ w → L u v = .inl e → L u w = .inl f → contact r e f
  matching : ∀ ⦃u v w n⦄, g u v → g u w → L u v = .inr n → L u w = .inr n → v = w
  small : ∀ k, Short g L (.inr k) b
  faces : ∀ ⦃u v w z⦄, g u v → g v w → g w z → g z u → u ≠ w → v ≠ z →
    (L u v = L w z ∨ L v w = L z u) ∨ (r u v ∧ r v w ∧ r w z ∧ r z u)

variable {L : V → V → Ref V} {K : V → V → Prop} {b : ℕ}

theorem Plan.proper (h : Plan g r K L b) {c : V → V → Fin q} (p : Proper r c) :
    Proper g (fun i j => read c (L i j)) := by
  refine ⟨fun e => congrArg (read c) (h.sym e),?_⟩
  intro a u v e f eq
  by_contra ne
  change read c (L a u) = read c (L a v) at eq
  cases y : L a u with
  | inl x =>
    cases z : L a v with
    | inl t =>
      rw [y,z] at eq
      exact different p (h.fix e f ne y z) (Sum.inl.inj eq)
    | inr t => rw [y,z] at eq;cases eq
  | inr x =>
    cases z : L a v with
    | inl t => rw [y,z] at eq;cases eq
    | inr t =>
      rw [y,z] at eq
      have ht : x = t := Sum.inr.inj eq
      subst t
      exact ne (h.matching e f y z)

theorem Track.map {A B : Type} {t : V → V → A} {a : A} {n : ℕ} {S : Finset V}
    (h : Track g t a n S) (f : A → B) : Track g (fun u v => f (t u v)) (f a) n S := by
  induction h with
  | start u v e col U m => exact .start u v e (congrArg f col) U m
  | step _ u v p w e col m k y z j l U t' ih =>
    exact .step ih u v p w e (congrArg f col) m k y z j l U t'

theorem Plan.bounded (h : Plan g r K L b) (c : V → V → Fin q) :
    Bounded g (fun i j => read c (L i j)) b := by
  rintro (i|k) notOld
  · exact (notOld ⟨i,rfl⟩).elim
  have back' {a : Ref V} (v : read c a = .inr k) : a = .inr k := by
    cases a with
    | inl => cases v
    | inr => exact congrArg Sum.inr (Sum.inr.inj v)
  intro u v e te
  obtain ⟨n,S,t',lim,p⟩ := h.small k e (back' te)
  exact ⟨n,S,t'.map (read c),lim,fun _ _ z w => p z (back' w)⟩

end Quartic.Patch
