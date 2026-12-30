import Quartic.SelectFan
namespace Quartic.Fan
open Finset
variable {V : Type} {g K : V → V → Prop} {x i j p r a b u v : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

def pairAt (a b u v : V) := (u = a ∧ v = b) ∨ (v = a ∧ u = b)

theorem pairAt.rev (h : pairAt a b u v) : pairAt a b v u := Or.symm h
theorem pairAt.un (h : pairAt a b u v) : u = a ∨ u = b :=
  h.imp And.left And.right
theorem pairAt.inj (h : pairAt a b u v) (s : pairAt a b u i) : v = i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases s with ⟨l,t⟩|⟨l,t⟩ <;> simp_all

noncomputable def edgeUpdate (c : V → V → Fin q) (a b : V) (m : Fin q) (u v : V) : Fin q := by
  classical
  exact if pairAt a b u v then m else c u v

def Allowed (K : V → V → Prop) (c : V → V → Fin q) (A : V → Prop) (d : V → Fin q) :=
  ∀ ⦃u v⦄, A u → K u v → d u ≠ c u v

theorem fresh [Fintype V] (deg : AtMost g 4) (hq : 25 ≤ q)
    (c : V → V → Fin q) (d : V → Fin q) (a b : V) :
    ∃ m, ∀ u, u = a ∨ u = b → d u ≠ m ∧ ∀ v, g u v → m ≠ c u v := by
  classical
  let N (u) := univ.filter (g u)
  let L (u) := insert (d u) ((N u).image (c u))
  have size (u) : (L u).card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add (card_image_le.trans (deg u (N u) (fun _ i => (mem_filter.mp i).2))) (Nat.le_refl 1))
  have lim : (L a ∪ L b).card ≤ 10 :=
    (card_union_le _ _).trans (Nat.add_le_add (size a) (size b))
  obtain ⟨m,e⟩ : ∃ m, m ∉ L a ∪ L b := by
    by_contra! n
    have := card_le_card (show (univ : Finset (Fin q)) ⊆ L a ∪ L b from fun i _ => n i)
    rw [card_univ,Fintype.card_fin] at this;omega
  refine ⟨m,fun u t => ?_⟩
  have out : m ∉ L u := by
    rcases t with rfl|rfl
    · exact fun i => e (mem_union_left _ i)
    exact fun i => e (mem_union_right _ i)
  exact ⟨fun w => out (w ▸ mem_insert_self (d u) _),fun v g' w =>
    out (mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,g'⟩,w.symm⟩))⟩

theorem fill [Fintype V] (s : Simple g) (deg : AtMost g 4) (hq : 25 ≤ q)
    {A : V → Prop} {d : V → Fin q} (ks : ∀ ⦃u v⦄, K u v → K v u)
    (kp : Proper K c) (sub : ∀ ⦃u v⦄, K u v → g u v) (avoid : Allowed K c A d) :
    ∃ C, Proper g C ∧ Allowed g C A d ∧ ∀ u v, K u v → C u v = c u v := by
  classical
  suffices aux : ∀ S : Finset (V × V), (∀ u v, g u v → ¬K u v → (u,v) ∈ S) →
      ∃ C, Proper g C ∧ Allowed g C A d ∧ ∀ u v, K u v → C u v = c u v from
    aux univ (fun _ _ _ _ => mem_univ _)
  intro S
  induction S using Finset.induction_on generalizing K c with
  | empty =>
    intro complete
    have kg (u v) : K u v ↔ g u v :=
      ⟨fun e => sub e,fun e => by by_contra h;have := complete u v e h;simp at this⟩
    have eq : K = g := by funext u v;exact propext (kg u v)
    subst K;exact ⟨_,kp,avoid,by intros;rfl⟩
  | @insert e S _ ih =>
    obtain ⟨a,b⟩ := e
    intro complete
    by_cases use : g a b ∧ ¬K a b
    · obtain ⟨m,good⟩ := fresh deg hq c d a b
      let T (u v) := K u v ∨ pairAt a b u v
      let C := edgeUpdate c a b m
      have ts : ∀ ⦃u v⦄, T u v → T v u := fun _ _ t => t.imp (fun h => ks h) pairAt.rev
      have su : ∀ ⦃u v⦄, T u v → g u v := by
        rintro u v (t|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact sub t
        · exact use.1
        exact s.2 _ _ use.1
      have old {u v} (t : K u v) : C u v = c u v := by
        have h : ¬pairAt a b u v := by
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact use.2 t
          exact use.2 (ks t)
        exact if_neg h
      have put {u v} (t : pairAt a b u v) : C u v = m := if_pos t
      have tp : Proper T C := by
        constructor
        · rintro u v (t|t)
          · rw [old t,old (ks t),kp.sym t]
          rw [put t,put t.rev]
        rintro u v w (l|l) (f|f) z
        · rw [old l,old f] at z;exact kp.inj l f z
        · rw [old l,put f] at z;exact ((good _ f.un).2 _ (sub l) z.symm).elim
        · rw [put l,old f] at z;exact ((good _ l.un).2 _ (sub f) z).elim
        exact l.inj f
      have al : Allowed T C A d := by
        rintro u v au (t|t)
        · rw [old t];exact avoid au t
        rw [put t];exact (good _ t.un).1
      obtain ⟨D,w,f,l⟩ := ih ts tp su al (by
        intro u v t no
        rcases mem_insert.mp (complete u v t (fun h => no (.inl h))) with eq|o
        · cases eq;exact (no (.inr (.inl ⟨rfl,rfl⟩))).elim
        exact o)
      exact ⟨D,w,f,fun u v t => (l u v (.inl t)).trans (old t)⟩
    refine ih ks kp sub avoid ?_
    intro u v t no
    rcases mem_insert.mp (complete u v t no) with eq|o
    · cases eq;exact (use ⟨t,no⟩).elim
    exact o

end Quartic.Fan
