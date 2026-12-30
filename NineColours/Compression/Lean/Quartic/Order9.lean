-- Adapted from PAIR13 Ordered.lean and Choose.lean.
import Quartic.Reduction

namespace Quartic.Core
open Finset Fan Patch
variable {V : Type} {g r K : V → V → Prop} {L : V → V → Ref V} {q : ℕ}

noncomputable def prior (n : ℕ) : Ref V → Prop :=
  Sum.elim (fun _ => True) (fun k => k < n)

variable [Fintype V]

noncomputable def past (g : V → V → Prop) (L : V → V → Ref V) (n : ℕ) : Finset (Ref V) := by
  classical
  exact ((univ : Finset (V × V × V)).filter
    (fun p => g p.1 p.2.1 ∧ g p.1 p.2.2 ∧ L p.1 p.2.1 = .inr n ∧ prior n (L p.1 p.2.2))).image
    (fun p => L p.1 p.2.2)

def Score (g : V → V → Prop) (L : V → V → Ref V) :=
  ∀ n, (past g L n).card ≤ 8

structure Plan9 (g r K : V → V → Prop) (L : V → V → Ref V) : Prop where
  sym : ∀ ⦃u v⦄, g u v → L u v = L v u
  pin : ∀ ⦃u v⦄, K u v → ∃ e, L u v = .inl e ∧ pairAt e.1 e.2 u v
  fix : ∀ ⦃u v w e f⦄, g u v → g u w → v ≠ w → L u v = .inl e → L u w = .inl f → contact r e f
  matching : ∀ ⦃u v w n⦄, g u v → g u w → L u v = .inr n → L u w = .inr n → v = w
  faces : ∀ ⦃u v w z⦄, g u v → g v w → g w z → g z u → u ≠ w → v ≠ z →
    (L u v = L w z ∨ L v w = L z u) ∨ (r u v ∧ r v w ∧ r w z ∧ r z u)


theorem ranked (h : Plan9 g r K L) (test : Score g L) {c : V → V → Fin q}
    (pr : Proper r c) (hq : 9 ≤ q) :
    ∃ f : Ref V → Fin q, (∀ e, f (.inl e) = c e.1 e.2) ∧ Proper g (fun x y => f (L x y)) := by
  classical
  have aux (n : ℕ) : ∃ f : Ref V → Fin q, (∀ e, f (.inl e) = c e.1 e.2) ∧
      ∀ ⦃x y z⦄, g x y → g x z → prior n (L x y) → prior n (L x z) →
        f (L x y) = f (L x z) → y = z := by
    induction n with
    | zero =>
      let f : Ref V → Fin q := Sum.elim (fun e => c e.1 e.2) (fun _ => ⟨0,by omega⟩)
      refine ⟨f,fun _ => rfl,?_⟩
      have old (u : Ref V) (a : prior 0 u) : ∃ e, u = .inl e := by
        cases u with
        | inl e => exact ⟨_,rfl⟩
        | inr k => exact False.elim ((Nat.not_lt_zero k) a)
      intro x y z e s m u eq
      obtain ⟨a,w⟩ := old _ m
      obtain ⟨b,t⟩ := old _ u
      rw [w,t] at eq
      by_contra ne
      exact different pr (h.fix e s ne w t) eq
    | succ n ih =>
      obtain ⟨f,old,p⟩ := ih
      have bound : ((past g L n).image f).card < q :=
        lt_of_le_of_lt (card_image_le.trans (test n)) (by omega)
      obtain ⟨m,out⟩ : ∃ m, m ∉ (past g L n).image f := by
        by_contra! bad
        have := card_le_card (show univ ⊆ (past g L n).image f from fun i _ => bad i)
        rw [card_univ,Fintype.card_fin] at this
        omega
      let f' (u : Ref V) := if u = .inr n then m else f u
      have earlier {u : Ref V} (v : prior (n+1) u) (l : u ≠ .inr n) : prior n u := by
        cases u with
        | inl => trivial
        | inr k =>
          have ne : k ≠ n := fun a => l (congrArg Sum.inr a)
          change k < n+1 at v
          change k < n
          omega
      have side {x y z} (e : g x y) (r' : g x z) (m' : L x y = .inr n) (w : prior n (L x z))
          (ne : L x z ≠ .inr n) : f' (L x y) ≠ f' (L x z) := by
        intro t
        have mem : L x z ∈ past g L n := mem_image.mpr
          ⟨(x,y,z),mem_filter.mpr ⟨mem_univ _,e,r',m',w⟩,rfl⟩
        rw [show f' (L x y) = m from if_pos m',show f' (L x z) = f (L x z) from if_neg ne] at t
        exact out (mem_image.mpr ⟨_,mem,t.symm⟩)
      refine ⟨f',fun i => (if_neg (by simp : (Sum.inl i : Ref V) ≠ .inr n)).trans (old i),?_⟩
      intro x y z e r' u v eq
      by_cases l : L x y = .inr n <;> by_cases k : L x z = .inr n
      · exact h.matching e r' l k
      · exact (side e r' l (earlier v k) k eq).elim
      · exact (side r' e k (earlier u l) l eq.symm).elim
      rw [show f' (L x y) = f (L x y) from if_neg l,show f' (L x z) = f (L x z) from if_neg k] at eq
      exact p e r' (earlier u l) (earlier v k) eq
  let index (i : V × V) := Sum.elim (fun (_ : V × V) => 0) id (L i.1 i.2)
  let n := univ.sup index
  have all (x y) : prior (n+1) (L x y) := by
    have a : Sum.elim (fun (_ : V × V) => 0) id (L x y) ≤ n :=
      le_sup (f:=index) (mem_univ (x,y))
    cases w : L x y with
    | inl => trivial
    | inr k =>
      rw [w] at a
      exact Nat.lt_succ_of_le a
  obtain ⟨f,o,p⟩ := aux (n+1)
  exact ⟨f,o,fun e => congrArg f (h.sym e),fun e l => p e l (all _ _) (all _ _)⟩

def Checked (g r A : V → V → Prop) :=
  ∀ M : V → V → Prop, Sub M r → (∀ ⦃u v⦄, M u v → M v u) →
    (∀ i, Two r i → Light M i) → ∃ L, Plan9 g r (fun i j => M i j ∨ A i j) L ∧ Score g L


/-- The directions can be chosen after the retained witnesses are fixed.
No bound on the sizes of free matching classes is needed. -/
theorem fixedChoice {A M : V → V → Prop} (ar : Sub A r) (test : Checked g r A)
    (mr : Sub M r) (sw : ∀ ⦃a b⦄, M a b → M b a) (light : ∀ i, Two r i → Light M i)
    {c : V → V → Fin q} (p : Proper r c)
    (oldFaces : ∀ ⦃i j k l⦄, r i j → r j k → r k l → r l i → i ≠ k → j ≠ l →
      (M i j ∧ M k l ∧ c i j = c k l) ∨ (M j k ∧ M l i ∧ c j k = c l i))
    (hq : 9 ≤ q) :
    ∃ C : V → V → Fin q, Proper g C ∧ Safe g C ∧ ∀ ⦃u v⦄, M u v ∨ A u v → C u v = c u v := by
  obtain ⟨T,plan,cost⟩ := test M mr sw light
  obtain ⟨f,old,proper⟩ := ranked plan cost p hq
  have keep {i j} (m : M i j ∨ A i j) : f (T i j) = c i j := by
    have e : r i j := m.elim (fun e => mr e) (fun e => ar e)
    obtain ⟨u,y,v⟩ := plan.pin m
    rw [y,old]
    rcases v with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [←a,←b,p.sym e]
  refine ⟨_,proper,?_,fun {_ _} e => keep e⟩
  intro i j k l e w a u o n
  rcases plan.faces e w a u o n with m|⟨m,b,c',s⟩
  · exact m.imp (congrArg f) (congrArg f)
  rcases oldFaces m b c' s o n with ⟨h,y,k'⟩|⟨h,y,k'⟩
  · exact .inl ((keep (.inl h)).trans (k'.trans (keep (.inl y)).symm))
  exact .inr ((keep (.inl h)).trans (k'.trans (keep (.inl y)).symm))

theorem ordered {x : V} {A : V → V → Prop} (uni : Unique g) (sr : Simple r) (rg : Sub r g)
    (off : ∀ a, ¬r x a) (ar : Sub A r) (test : Checked g r A)
    {c : V → V → Fin q} (p : Proper r c) (ok : Safe r c) (hq : 9 ≤ q) :
    ∃ C : V → V → Fin q, Proper g C ∧ Safe g C ∧ ∀ ⦃u v⦄, A u v → C u v = c u v := by
  have ru : Unique r := fun {_ _ _ _ _} ne e f j k m n =>
    uni ne (rg e) (rg f) (rg j) (rg k) (rg m) (rg n)
  obtain ⟨M,z,light⟩ := choose sr ru off p ok
  have drop {i j} (e : r i j) : dropAt r x i j :=
    ⟨e,fun eq => off j (eq ▸ e),fun eq => off i (eq ▸ sr.2 _ _ e)⟩

  obtain ⟨C,pr,sf,kept⟩ := fixedChoice (M:=M) ar test (fun {_ _} h => (z.sub h).1)
    (fun {_ _} h => z.sym h) light p
    (fun {_ _ _ _} e f k l ne n => z.witness ⟨drop e,drop f,drop k,drop l,ne,n⟩) hq
  exact ⟨C,pr,sf,fun {_ _} h => kept (.inr h)⟩

end Quartic.Core
