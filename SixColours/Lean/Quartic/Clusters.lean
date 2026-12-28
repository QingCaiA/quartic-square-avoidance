import Quartic.Obstacles
namespace Quartic
open Finset
variable {V : Type} {g : V → V → Prop} {x y z : V} {n m : ℕ}

inductive Route (g : V → V → Prop) (x : V) : ℕ → V → Prop where
  | start : Route g x 0 x
  | push {n : ℕ} {y z : V} : Route g x n y → g y z → Route g x (n+1) z

/-- Bounded components on the hot vertices, using paths of up to
25 edges in the whole graph as adjacencies. -/
def Clusters (g : V → V → Prop) (m : ℕ) :=
  ∀ x, Hot g x → ∃ S : Finset V, S.card ≤ m ∧ x ∈ S ∧
    ∀ y ∈ S, Hot g y → ∀ z, Hot g z → ∀ d, d ≤ 25 → Route g y d z → z ∈ S

namespace Strip
variable (L : Strip g n)

theorem along (i : ℤ) (b : Bool) (d : ℕ) (l : 0 ≤ i) (u : i + d ≤ n) :
    Route g (L.v i b) d (L.v (i+d) b) := by
  induction d with
  | zero => simpa using Route.start (g := g) (x := L.v i b)
  | succ d ih =>
    rw [show i+↑(d+1) = i+↑d+1 by omega]
    exact .push (ih (by omega)) (L.rail _ (by omega) (by omega) b)

theorem close (s : Simple g) {i j : ℤ} {b c : Bool} (l : 0 < i) (p : i < j)
    (k : j ≤ i+24) (r : j < n) : ∃ d, d ≤ 25 ∧ Route g (L.v i b) d (L.v j c) := by
  have h := L.along i b (j-i).toNat (by omega) (by omega)
  rw [show i+↑(j-i).toNat = j by omega] at h
  by_cases e : c = b
  · subst c
    exact ⟨_,by omega,h⟩
  exact ⟨_,by omega,.push h (L.basic s ⟨by omega,r⟩ (.inl ⟨rfl,e⟩))⟩

variable [DecidableEq V]

theorem crowded (s : Simple g) (hot : Frequent L) (len : 24*(m+1)+1 ≤ n) :
    ¬ Clusters g m := by
  intro groups
  obtain ⟨j,l,u,c,b⟩ := hot 0 (by omega) (by omega)
  obtain ⟨S,size,mem,closed⟩ := groups _ b
  have seq (r : ℕ) (h : r ≤ m) :
      ∃ (i : ℤ) (a : Bool) (A : Finset V),
        0 < i ∧ i ≤ 24*((r : ℤ)+1) ∧ Hot g (L.v i a) ∧ L.v i a ∈ S ∧
        A ⊆ S ∧ A.card = r+1 ∧
        (∀ x ∈ A, ∃ (t : ℤ) (d : Bool), 0 < t ∧ t ≤ i ∧ x = L.v t d) := by
    induction r with
    | zero =>
      refine ⟨j,c,{L.v j c},l,by omega,b,mem,singleton_subset_iff.mpr mem,card_singleton _,?_⟩
      intro z p
      exact ⟨_,_,l,le_rfl,mem_singleton.mp p⟩
    | succ r ih =>
      obtain ⟨i,a,A,lo,hi,ha,ia,sub,num,all⟩ := ih (by omega)
      obtain ⟨k,ik,ku,d,w⟩ := hot i (by omega) (by omega)
      obtain ⟨t,q,p⟩ := L.close (b := a) (c := d) s lo ik ku (by omega)
      have inside := closed _ ia ha _ w _ q p
      have fresh : L.v k d ∉ A := by
        intro y
        obtain ⟨j',c',l',h',e⟩ := all _ y
        have := (L.inj (by omega) (by omega) (by omega) (by omega) e).1
        omega
      refine ⟨k,d,insert (L.v k d) A,by omega,by omega,w,inside,insert_subset inside sub,
        by rw [card_insert_of_not_mem fresh,num],?_⟩
      intro z ez
      rcases mem_insert.mp ez with rfl|o
      · exact ⟨k,d,by omega,le_rfl,rfl⟩
      obtain ⟨v,f,k',e,j'⟩ := all _ o
      exact ⟨v,f,k',by omega,j'⟩
  obtain ⟨_,_,_,_,_,_,_,sub,num,_⟩ := seq m le_rfl
  have := card_le_card sub
  omega

end Strip

theorem clustered_palette [DecidableEq V] [Fintype V]
    (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (c : Clusters g m) : Free g (palette (24*(m+1))) := by
  by_contra no
  obtain ⟨r,b,u⟩ := extract s d av no
  obtain ⟨L⟩ := critical_long (n := 24*(m+1)) u (general_width u.2.1) (Nat.lt_succ_self _)
  have h := (critical_frequent u (palette_large (by omega)) L).mono b
  exact (L.widen b).crowded s h le_rfl c

end Quartic
