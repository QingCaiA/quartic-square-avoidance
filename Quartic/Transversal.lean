import Quartic.Select

namespace Quartic
open Finset
variable {X E : Type}

/-- A selected link meets at most one other selected link. -/
def Sparse (r : X → Finset E) (p : X → Prop) :=
  ∀ x y z, p x → p y → p z → Meet r x y → Meet r x z → y = z

private theorem neighbours (r : X → Finset E) (size : ∀ x, (r x).card = 2)
    (thin : Thin r) (x : X) :
    ∀ y z w, Meet r x y → Meet r x z → Meet r x w → y = z ∨ y = w ∨ z = w := by
  classical
  have same {a b : X} (e : E) (ea : e ∈ r a) (eb : e ∈ r b)
      (ex : e ∈ r x) (na : x ≠ a) (nb : x ≠ b) : a = b :=
    ((thin e _ _ _ ex ea eb).resolve_left na).resolve_left nb
  rintro y z w ⟨ny,e,ex,ey⟩ ⟨nz,f,fx,fz⟩ ⟨nw,d,dx,dw⟩
  by_cases ef : e = f
  · subst f
    exact Or.inl (same _ ey fz ex ny nz)
  have sub : ({e,f} : Finset E) ⊆ r x := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have he : ({e,f} : Finset E) = r x :=
    eq_of_subset_of_card_le sub (by rw [card_pair ef,size])
  rw [← he,mem_insert,mem_singleton] at dx
  rcases dx with rfl|rfl
  · exact Or.inr (Or.inl (same _ ey dw ex ny nw))
  · exact Or.inr (Or.inr (same _ fz dw fx nz nw))

/-- Incidence form of Haxell–Szabó–Tardos, Corollary 4.3. -/
theorem pick [Fintype X] [Fintype E] (r : X → Finset E) (size : ∀ x, (r x).card = 2)
    (thin : Thin r) (m : X → X) (inv : Function.Involutive m) (neq : ∀ x, x ≠ m x) :
    ∃ p : X → Prop, (∀ x, p x ↔ ¬ p (m x)) ∧ Sparse r p := by
  classical
  rcases isEmpty_or_nonempty X with he|ha
  · exact ⟨fun _ => False,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  obtain ⟨a⟩ := ha
  obtain ⟨o,cov,uniq⟩ := owners r size thin
  obtain ⟨k,⟨_,_,sel,inj,early⟩,_⟩ :=
    plan r m inv neq o cov uniq thin univ (fun _ _ => mem_univ _) a (mem_univ _)
  refine ⟨fun x => 0 < k x,fun x => ?_,?_⟩
  · simpa using sel x (mem_univ _)
  intro x y z px py pz xy xz
  change 0 < k x at px
  change 0 < k y at py
  change 0 < k z at pz
  apply Classical.byContradiction
  intro yz
  have late {u v : X} (hu : 0 < k u) (hv : 0 < k v)
      (xu : Meet r x u) (xv : Meet r x v) (uv : u ≠ v) : k x < k u := by
    rcases lt_trichotomy (k x) (k u) with l|eq|l
    · exact l
    · exact (xu.1 (inj _ _ px hu eq)).elim
    obtain ⟨e,ex,eu⟩ := xu.2
    obtain ⟨_,w,_,xw,d,zero⟩ := early _ _ _ hu l ex eu
    have vw := ((neighbours r size thin x _ _ _ xu xv xw).resolve_left uv).resolve_left d.symm
    exact (hv.ne' (vw.symm ▸ zero)).elim
  obtain ⟨e,ex,ey⟩ := xy.2
  obtain ⟨f,fx,fz⟩ := xz.2
  have eq := uniq e f x (early _ _ _ px (late py pz xy xz yz) ey ex).1
    (early _ _ _ px (late pz py xz xy (Ne.symm yz)) fz fx).1
  subst f
  exact yz (((thin e x y z ex ey fz).resolve_left xy.1).resolve_left xz.1)

end Quartic
