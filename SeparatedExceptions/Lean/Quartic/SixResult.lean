import Quartic.SixBoth

-- Original Bend.Host declaration from Panel, without the unrelated search modules.
namespace Quartic.Bend
variable {V : Type}
structure Host (g : V → V → Prop) : Prop where
  s : Simple g
  d : AtMost g 4
end Quartic.Bend

namespace Quartic.Six
open Finset B1 Neon Triple
variable {V : Type} {g : V → V → Prop} {p x z : V}

def Separated [DecidableEq V] (g : V → V → Prop) (p : V) : Prop :=
  ∀ (r : Rows g p) ⦃x z⦄, r.Ends x z → r.U x ≠ r.U z ∧ ¬r.Adj (r.U x) (r.U z)

theorem separated [DecidableEq V] (av : Avoidable g) : Separated g p :=
  fun _ _ _ e => ⟨e.apart av,e.separate av⟩

theorem Rows.canonical {r u : Rows g p} (x : V) : r.C x = u.C x := by
  by_cases n : x = p
  · subst x; rw [r.empty,u.empty]
  obtain ⟨a,l,d⟩ := r.mate n
  have t := r.eqRich n l d
  exact eq_of_subset_of_card_le (fun z i => u.fill t ⟨r.edge i,r.edge (d ▸ i : z ∈ r.C a)⟩)
    ((u.size n).trans (r.size n).symm).le

theorem forks [Fintype V] {r : Rows g p} (ex : r.Fork x) : Free g 6 := by
  classical
  have h {a} (i : p ∈ r.C a) : r.Fork a := ⟨r.np i,fun n => Rows.noMix ⟨n,i⟩ ex⟩
  by_cases s : r.Single
  · exact Rows.plainFree (fun {_} => h) ex s
  exact Rows.diamondFree (fun {_} => h) ex s

theorem sufficient [Fintype V] [DecidableEq V] (s : Simple g) (d : AtMost g 4)
    (one : ∀ x, Poor g x ↔ x = p) (t : Aligned g) (e : Separated g p) : Free g 6 := by
  classical
  obtain ⟨r⟩ := rows ⟨s,d,t⟩ one
  by_cases h : ∃ x, p ∈ r.C x
  · obtain ⟨x,i⟩ := h
    by_cases m : r.Reg x
    · have a : r.End x := ⟨m,i⟩
      obtain ⟨z,j,n⟩ := r.anotherEnd a
      have w : r.Ends x z := ⟨a,j,n⟩
      exact Rows.endpointLocal w (e r w).1 (e r w).2
    exact forks (show r.Fork x from ⟨r.np i,m⟩)
  apply zeroLocal s d t one
  intro x n k
  exact h ⟨x,(r.loss n).mp ⟨not_not.mp (fun m => n ((one _).mp m)),k⟩⟩

theorem classify [Fintype V] [DecidableEq V] (s : Simple g) (d : AtMost g 4)
    (one : ∀ x, Poor g x ↔ x = p) :
    (Avoidable g ↔ Aligned g ∧ Separated g p) ∧ (Free g 6 ↔ Aligned g ∧ Separated g p) := by
  have nec (a : Avoidable g) : Aligned g ∧ Separated g p := ⟨aligns ⟨s,d,a⟩,separated a⟩
  have suff (h : Aligned g ∧ Separated g p) := sufficient s d one h.1 h.2
  exact ⟨⟨nec,fun h => (suff h).possible⟩,⟨fun h => nec h.possible,suff⟩⟩

/-- Uniform and sharp over the whole singleton class. No incidence hypothesis at p. -/
theorem six [Fintype V] (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (one : ∀ x, Poor g x ↔ x = p) : Free g 6 := by
  classical
  exact sufficient s d one (aligns ⟨s,d,av⟩) (separated av)

theorem through [Fintype V] (h : Bend.Host g) (av : Avoidable g) (one : ∀ x, Poor g x ↔ x = p)
    (_on : ∃ a z b, Quad g p a z b) : Free g 6 :=
  six h.s h.d av one

theorem optimum (q : ℕ) :
    (∀ (V : Type) [Fintype V] (g : V → V → Prop) (p : V), Simple g → AtMost g 4 →
      Avoidable g → (∀ x, Poor g x ↔ x = p) → Free g q) ↔ 6 ≤ q := by
  constructor
  · intro a
    exact (threshold Core.six Core.noFive q).mp (a _ _ _ Core.simple Core.degree.1
      Core.six.possible Core.poor)
  exact fun n _ _ _ _ s d a one => enlarge n (six s d a one)

end Quartic.Six

