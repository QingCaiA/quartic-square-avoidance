import Quartic.Choose

namespace Quartic.Patch
open Fan
variable {V : Type} {g r K A : V → V → Prop} {q b : ℕ} {x : V} {L : V → V → Ref V}

/-- A boundary certificate, uniformly over all marking patterns. The extra
set A (usually the exterior graph) is fixed independently of the pattern. -/
def Tested (g r A : V → V → Prop) (b : ℕ) :=
  ∀ M : V → V → Prop, Sub M r → (∀ ⦃u v⦄, M u v → M v u) →
    (∀ i, Two r i → Light M i) → ∃ L, Plan g r (fun i j => M i j ∨ A i j) L b

theorem Plan.fixed (h : Plan g r K L b) {c : V → V → Fin q} (p : Proper r c)
    {i j} (m : K i j) (e : r i j) : read c (L i j) = .inl (c i j) := by
  obtain ⟨a,y,w⟩ := h.pin m
  rw [y]
  change Sum.inl (c a.1 a.2) = (Sum.inl (c i j) : Tone q)
  rcases w with ⟨m',n⟩|⟨m',n⟩
  · rw [m',n]
  rw [←m',←n,p.sym e]

theorem Plan.sound (h : Plan g r K L b) {c : V → V → Fin q} (p : Proper r c)
    (old : ∀ ⦃u v w z⦄, r u v → r v w → r w z → r z u → u ≠ w → v ≠ z →
      (K u v ∧ K w z ∧ c u v = c w z) ∨ (K v w ∧ K z u ∧ c v w = c z u)) :
    Safe g (fun i j => read c (L i j)) := by
  intro u v w z e f j k m n
  rcases h.faces e f j k m n with o|⟨a,d,l,r'⟩
  · exact o.imp (congrArg (read c)) (congrArg (read c))
  rcases old a d l r' m n with ⟨i,t,q'⟩|⟨i,t,q'⟩
  · left
    exact (h.fixed p i a).trans ((congrArg Sum.inl q').trans (h.fixed p t l).symm)
  right
  exact (h.fixed p i d).trans ((congrArg Sum.inl q').trans (h.fixed p t r').symm)

variable [Fintype V]

theorem reconstruct (s : Simple g) (d : AtMost g 4)
    (uni : Unique g) (sr : Simple r) (rg : Sub r g) (off : ∀ a, ¬ r x a)
    (ar : Sub A r) (test : Tested g r A b)
    {c : V → V → Fin q} (p : Proper r c) (ok : Safe r c) (hq : 4*b+2 < q) :
    ∃ C : V → V → Fin q, Proper g C ∧ Safe g C ∧ ∀ ⦃u v⦄, A u v → C u v = c u v := by
  have ru : Unique r := fun {_ _ _ _ _} ne e f j k m n =>
    uni ne (rg e) (rg f) (rg j) (rg k) (rg m) (rg n)
  obtain ⟨M,z,light⟩ := choose sr ru off p ok
  obtain ⟨T,plan⟩ := test M (fun {_ _} h => (z.sub h).1) (fun {_ _} h => z.sym h) light
  have drop {i j} (e : r i j) : dropAt r x i j :=
    ⟨e,fun eq => off j (eq ▸ e),fun eq => off i (eq ▸ sr.2 _ _ e)⟩
  have w : Safe g (fun i j => read c (T i j)) := by
    apply plan.sound p
    intro u v y t a e f l m n
    rcases z.witness ⟨drop a,drop e,drop f,drop l,m,n⟩ with ⟨z1,z2,h⟩|⟨z1,z2,h⟩
    · exact .inl ⟨.inl z1,.inl z2,h⟩
    exact .inr ⟨.inl z1,.inl z2,h⟩
  obtain ⟨C,proper,safe,save⟩ := repaint s d (plan.proper p) w (plan.bounded c) hq
  exact ⟨C,proper,safe,fun {_ _} h => save (plan.fixed p (.inr h) (ar h))⟩

omit [Fintype V] in
theorem lower (rg : Sub r g) (h : Free g q) : Free r q := by
  obtain ⟨c,p,z⟩ := h
  exact ⟨c,⟨fun e => p.sym (rg e),fun e f => p.inj (rg e) (rg f)⟩,
    fun _ _ _ _ e f k l => z (rg e) (rg f) (rg k) (rg l)⟩

theorem erase (s : Simple g) (d : AtMost g 4)
    (uni : Unique g) (sr : Simple r) (rg : Sub r g) (off : ∀ a, ¬r x a)
    (ar : Sub A r) (test : Tested g r A b) (hq : 4*b+2 < q) :
    Free g q ↔ Free r q := by
  refine ⟨lower rg,?_⟩
  rintro ⟨c,p,z⟩
  obtain ⟨C,h,y,_⟩ := reconstruct s d uni sr rg off ar test p z hq
  exact ⟨C,h,y⟩

theorem pair {y : V} (s : Simple g) (d : AtMost g 4)
    (uni : Unique g) (sr : Simple r) (rg : Sub r g) (off : ∀ a, ¬r x a)
    (off' : ∀ a, ¬r y a) (ar : Sub A r) (test : Tested g r A b) (hq : 23 ≤ q) (hb : b ≤ 5) :
    Free g q ↔ Free (dropAt (dropAt g x) y) q := by
  refine ⟨fun a => restrict (restrict a x) y,fun h => ?_⟩
  apply (erase s d uni sr rg off ar test (q:=q) (by omega)).mpr
  apply lower _ h
  intro i j e
  exact ⟨⟨rg e,fun t => off j (t ▸ e),fun t => off i (t ▸ sr.2 _ _ e)⟩,
    fun t => off' j (t ▸ e),fun t => off' i (t ▸ sr.2 _ _ e)⟩

end Quartic.Patch
