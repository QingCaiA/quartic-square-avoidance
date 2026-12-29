import Quartic.Strip
namespace Quartic
open Finset
namespace Strip
variable {V : Type} {g : V → V → Prop} {n : ℕ} (L : Strip g n)
  {i j k : ℤ} {b c d : Bool} {x y : V}

theorem alternate (s : Simple g) (a : Calm L) (t : Site n i) (u : Site n j)
    (e : L.Extra i b x) (f : L.Extra j c y) (m : j = i-1 ∨ j = i+1) : c ≠ b := by
  rintro rfl
  exact L.high s u f ((a i t.1 t.2 _ _ (L.basic s t
    (show Near i c j c from .inr ⟨m,rfl⟩))).resolve_left (L.high s t e))

theorem noThree (s : Simple g) (a : Calm L) (av : Avoidable g)
    (t : Site n i) (u : Site n j) (w : Site n k) (ij : i = j-1) (kj : k = j+1)
    (p : L.Tag i x) (q : L.Tag j x) (r : L.Tag k x) : False := by
  obtain ⟨b,p⟩ := p
  obtain ⟨c,q⟩ := q
  obtain ⟨d,r⟩ := r
  have bc := L.alternate s a u t q p (.inl ij)
  have dc := L.alternate s a u w q r (.inr kj)
  have eq : b = d := by cases b <;> cases c <;> cases d <;> first | rfl | contradiction
  subst d
  have S : Common g (L.v j c) (L.v i b) (L.v j b) :=
    ⟨L.basic s u (.inl ⟨rfl,bc⟩), L.basic s t (.inr ⟨.inr (by omega),rfl⟩)⟩
  have T : Common g (L.v j c) (L.v k b) (L.v j b) :=
    ⟨S.1,L.basic s w (.inr ⟨.inl (by omega),rfl⟩)⟩
  have U : Common g (L.v j c) (L.v i b) (L.v i c) :=
    ⟨L.basic s u (.inr ⟨.inl ij,rfl⟩),L.basic s t (.inl ⟨rfl,Ne.symm bc⟩)⟩
  have W : Common g (L.v j c) (L.v k b) (L.v k c) :=
    ⟨L.basic s u (.inr ⟨.inr kj,rfl⟩),L.basic s w (.inl ⟨rfl,Ne.symm bc⟩)⟩
  apply (neg_forces.mpr av)
  refine overlap s ?_ ?_ ?_ ⟨q.1,p.1⟩ S U ⟨q.1,r.1⟩ T W
    (L.outside s a u u q) (L.outside s a u t q) (L.outside s a u w q) ?_ ?_ ?_
  all_goals
    unfold Site at t u w
    intro e
    have h := (L.inj (by omega) (by omega) (by omega) (by omega) e).1
    omega

theorem capacity (s : Simple g) (a : Calm L) {m : ℤ}
    (ti : Site n i) (tj : Site n j) (tk : Site n k) (tm : Site n m)
    (p : L.Tag i x) (q : L.Tag j x) (r : L.Tag k x) (z : L.Tag m x)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : m = i ∨ m = j ∨ m = k := by
  obtain ⟨b,p⟩ := p
  obtain ⟨c,q⟩ := q
  obtain ⟨d,r⟩ := r
  obtain ⟨f,z⟩ := z
  have u := L.low s a ti p
  unfold Site at ti tj tk tm
  have h := three_full u (s.2 _ _ p.1) (s.2 _ _ q.1) (s.2 _ _ r.1)
    (fun e => ij (L.inj (by omega) (by omega) (by omega) (by omega) e).1)
    (fun e => ik (L.inj (by omega) (by omega) (by omega) (by omega) e).1)
    (fun e => jk (L.inj (by omega) (by omega) (by omega) (by omega) e).1) (s.2 _ _ z.1)
  rcases h with h|h|h <;>
    have m := (L.inj (by omega) (by omega) (by omega) (by omega) h).1 <;> omega

theorem same (s : Simple g) (a : Calm L) (h : AtMost g 4) (t : Site n i)
    (p : L.Tag i x) (q : L.Tag i y) : x = y :=
  (L.unique s a h t p.choose_spec q.choose_spec).2

def Ends (i j k : ℤ) := (j = i-1 ∧ k = i+1) ∨ (j = i+2 ∧ k = i)

def Joint (i : ℤ) := ∃ x, L.Tag i x ∧ L.Tag (i+1) x

def Cut (i : ℤ) := ¬L.Joint i ∧
  ∀ ⦃j k x⦄, Ends i j k → L.Tag j x → L.Tag k x →
    ∀ ⦃m⦄, j-2 ≤ m → m ≤ j+2 → L.Tag m x → m = j ∨ m = k

theorem afterJoint (s : Simple g) (a : Calm L) (h : AtMost g 4) (av : Avoidable g)
    (lo : 4 ≤ i) (hi : i+6 < n) (j : L.Joint i) : L.Cut (i+1) := by
  obtain ⟨x,p,q⟩ := j
  have no : ¬ L.Tag (i+1+1) x := fun r =>
    L.noThree s a av ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by omega) rfl p q r
  constructor
  · rintro ⟨y,b,c⟩
    obtain rfl := L.same s a h ⟨by omega,by omega⟩ q b
    exact no c
  rintro z k y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) b c m ml mh d
  · rw [Int.add_sub_cancel] at b
    obtain rfl := L.same s a h ⟨by omega,by omega⟩ p b
    exact (no c).elim
  obtain rfl := L.same s a h ⟨by omega,by omega⟩ q c
  have e := L.capacity s a ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ p q b d (by omega) (by omega) (by omega)
  omega

def Spaced (i : ℤ) := ∃ x, L.Tag i x ∧ L.Tag (i+2) x ∧ L.Tag (i+4) x

theorem exclude (s : Simple g) (a : Calm L) (h : AtMost g 4)
    (lo : 0 < i) (hi : i+8 < n) (p : L.Spaced i) (q : L.Spaced j)
    (d : j = i+2 ∨ j = i+4) : False := by
  obtain ⟨x,b,c,e⟩ := p
  obtain ⟨y,f,_,u⟩ := q
  have m : L.Tag j x := by rcases d with rfl|rfl <;> assumption
  obtain rfl := L.same s a h ⟨by omega,by omega⟩ m f
  have w := L.capacity s a ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ b c e u (by omega) (by omega) (by omega)
  omega

theorem findCut (s : Simple g) (a : Calm L) (h : AtMost g 4) (av : Avoidable g)
    (len : 25 ≤ n) : ∃ i : ℤ, 5 ≤ i ∧ i ≤ 19 ∧ L.Cut i := by
  by_contra none
  have no (j : ℤ) (l : 4 ≤ j) (u : j ≤ 18) : ¬ L.Joint j :=
    fun p => none ⟨j+1,by omega,by omega,L.afterJoint s a h av l (by omega) p⟩
  have forces (j : ℤ) (l : 7 ≤ j) (u : j ≤ 14) :
      L.Spaced j ∨ L.Spaced (j-3) := by
    by_contra absent
    apply none
    refine ⟨j,by omega,by omega,no j (by omega) (by omega),?_⟩
    intro t k z e b c m ml mh d
    have adj (p q : ℤ) (r : L.Tag p z) (w : L.Tag q z)
        (lb : 4 ≤ p) (ub : p ≤ 18) : q ≠ p+1 := by
      rintro rfl
      exact no p lb ub ⟨z,r,w⟩
    have nm := adj m t d b (by unfold Ends at e; omega) (by unfold Ends at e; omega)
    have mn := adj t m b d (by unfold Ends at e; omega) (by unfold Ends at e; omega)
    by_contra ne
    apply absent
    rcases e with ⟨et,ek⟩|⟨et,ek⟩ <;> subst t <;> subst k
    · right
      have eq : m = j-3 := by omega
      subst m
      exact ⟨z,d,by rw [show j-3+2=j-1 by omega]; exact b,
        by rw [show j-3+4=j+1 by omega]; exact c⟩
    left
    have eq : m = j+4 := by omega
    subst m
    exact ⟨z,c,b,d⟩
  have start {i : ℤ} (l : 7 ≤ i) (u : i ≤ 10) (p : L.Spaced i) : False := by
    have b := (forces (i+2) (by omega) (by omega)).resolve_left
      (fun v => L.exclude s a h (by omega) (by omega) p v (.inl rfl))
    have c := (forces (i+4) (by omega) (by omega)).resolve_left
      (fun v => L.exclude s a h (by omega) (by omega) p v (.inr rfl))
    exact L.exclude s a h (by omega) (by omega) b c (.inl (by omega))
  exact (forces 10 (by omega) (by omega)).elim
    (start (by omega) (by omega)) (start (by omega) (by omega))

end Strip
end Quartic
