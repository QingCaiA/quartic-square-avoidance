import Quartic.Boundary
namespace Quartic
open Finset
variable {V C : Type} [DecidableEq V] [Fintype V] {g : V → V → Prop}
  {d : ℕ} {p : Link g → Prop}

def LocalLists (g : V → V → Prop) (d : ℕ) (L : Edge V → Finset C) :=
  ∀ a, Live g a → ∀ B : Finset (Edge V), a ∈ B → B.card ≤ 3 →
    (∀ b ∈ B, b ≠ a → ∃ l : Link g, a ∈ side l ∧ b ∈ side l) →
    (∀ b ∈ B, ∀ f ∈ B, b ≠ f → Disjoint b f) →
    ∃ A : Finset C, limit d ≤ A.card ∧ ∀ b ∈ B, A ⊆ L b

private theorem available (h : Simple g) (nf : NoFan g) (c : Choice g p)
    {L : Edge V → Finset C} (ll : LocalLists g d L) {e} (l : Live g e) :
    ∃ A : Finset C, limit d ≤ A.card ∧ ∀ b ∈ bag side p e, A ⊆ L b := by
  obtain ⟨a,m,s,k⟩ := centre c.2 (width h) e
  have la : Live g a := by
    rcases inside.mp m with eq|⟨_,_,_,_,_,f,_⟩
    · exact eq ▸ l
    · exact live_side f
  refine ll a la _ m s ?_ ?_
  · intro b hb ne
    obtain ⟨i,_,u,v⟩ := k b hb ne
    exact ⟨i,u,v⟩
  · intro b hb f hf ne
    exact match_class h nf c (Together.trans c.2 (inside.mp hb).sym (inside.mp hf)) ne

/-- Greedy list choice on whole classes. Only representatives already
processed are required to respect their lists. -/
theorem assign [Nonempty C] (h : Simple g) (deg : AtMost g d) (nf : NoFan g)
    (c : Choice g p) {L : Edge V → Finset C} (ll : LocalLists g d L)
    (S : Finset (Edge V)) (live : ∀ b ∈ S, Live g b) :
    ∃ f : Edge V → C, (∀ a b, Together side p a b → f a = f b) ∧
      (∀ a ∈ S, f a ∈ L a) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬Disjoint a b → f a ≠ f b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary C,fun _ _ _ => rfl,by simp,by simp⟩
  | @insert e S _ ih =>
    have le := live e (mem_insert_self _ _)
    obtain ⟨f,k,t,q⟩ := ih (fun b m => live b (mem_insert_of_mem m))
    obtain ⟨A,n,sub⟩ := available h nf c ll le
    let B := bag side p e
    let N := B.biUnion (rim g)
    have lt : (N.image f).card < A.card :=
      lt_of_lt_of_le (lt_of_le_of_lt card_image_le (frontier h deg c le)) n
    have ns : ¬ A ⊆ N.image f := fun z => (not_le_of_gt lt) (card_le_card z)
    obtain ⟨v,m,out⟩ := Finset.not_subset.mp ns
    let F (b : Edge V) := if b ∈ B then v else f b
    have eq {a b} (u : Together side p a b) : a ∈ B ↔ b ∈ B :=
      ⟨fun ma => inside.mpr (Together.trans c.2 (inside.mp ma) u),
       fun mb => inside.mpr (Together.trans c.2 (inside.mp mb) u.sym)⟩
    have keep {a} (u : a ∈ insert e S) (no : a ∉ B) : a ∈ S :=
      (mem_insert.mp u).resolve_left (fun r => no (r.symm ▸ self _))
    have away {a b} (ma : a ∈ B) (mb : b ∈ insert e S) (d : a ≠ b)
        (nd : ¬ Disjoint a b) : F a ≠ F b := by
      have nb : b ∉ B := fun u =>
        nd (match_class h nf c (Together.trans c.2 (inside.mp ma).sym (inside.mp u)) d)
      have bn : b ∈ N := mem_biUnion.mpr ⟨a,ma,rim_mem.mpr ⟨live b mb,d.symm,nd⟩⟩
      simp only [F,if_pos ma,if_neg nb]
      exact fun e => out (mem_image.mpr ⟨b,bn,e.symm⟩)
    refine ⟨F,?_,?_,?_⟩
    · intro a b u
      simp only [F,eq u,k a b u]
    · intro a ha
      by_cases z : a ∈ B
      · rw [show F a = v from if_pos z]
        exact sub a z m
      rw [show F a = f a from if_neg z]
      exact t a (keep ha z)
    · intro a ha b hb ne nd
      by_cases za : a ∈ B
      · exact away za hb ne nd
      by_cases zb : b ∈ B
      · exact (away zb ha ne.symm (fun ds => nd ds.symm)).symm
      simp only [F,if_neg za,if_neg zb]
      exact q a (keep ha za) b (keep hb zb) ne nd

theorem paint [Nonempty C] (h : Simple g) (deg : AtMost g d) (nf : NoFan g)
    (c : Choice g p) {L : Edge V → Finset C} (ll : LocalLists g d L) :
    ∃ f : V → V → C, Proper g f ∧ Safe g f ∧ ∀ x y, g x y → f x y ∈ L {x,y} := by
  classical
  let S := univ.filter (Live g)
  have mem {x y} (e : g x y) : ({x,y} : Edge V) ∈ S :=
    mem_filter.mpr ⟨mem_univ _,x,y,e,rfl⟩
  obtain ⟨f,k,l,q⟩ := assign h deg nf c ll S (fun _ m => (mem_filter.mp m).2)
  have col {x y z w} (t : Quad g x y z w) (u : p (link t)) : f {x,y} = f {z,w} :=
    k _ _ (Step.join ⟨link t,u,first t,last t⟩)
  refine ⟨fun x y => f {x,y},⟨?_,?_⟩,?_,fun _ _ e => l _ (mem e)⟩
  · intro x y _
    rw [pair_comm]
  · intro x y z ex ey eq
    have co : ({x,y} : Edge V) = {x,z} := Classical.byContradiction (fun ne =>
      q _ (mem ex) _ (mem ey) ne (not_disjoint_iff.mpr ⟨x,by simp,by simp⟩) eq)
    have i : y ∈ ({x,z} : Edge V) := co ▸ (by simp : y ∈ ({x,y} : Edge V))
    rw [mem_insert,mem_singleton] at i
    exact i.resolve_left (sep h ex).symm
  · intro x y z w a b j u v t
    let s : Quad g x y z w := ⟨a,b,j,u,v,t⟩
    exact (one c s).imp (col s) (col s.rot)

end Quartic
