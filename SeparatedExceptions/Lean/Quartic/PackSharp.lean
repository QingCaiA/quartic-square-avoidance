import Quartic.PackEight
namespace Quartic.Pack
open Finset B1 Six Neon Triple
variable {V : Type} {g : V → V → Prop}

-- The counting argument uses only seven vertices (adapted from SixLocal).
theorem alignedSeven [Fintype V] (s : Simple g) (d : AtMost g 4) (l : Local g 7) :
    Aligned g := by
  classical
  let N (v : V) := univ.filter (g v)
  have nb (v) : (N v).card ≤ 4 := d _ _ (fun _ i => (mem_filter.mp i).2)
  have m {v u} (i : g v u) : u ∈ N v := mem_filter.mpr ⟨mem_univ _,i⟩
  constructor
  · intro x y ne T k
    let B := insert x (insert y (N x))
    have small : B.card ≤ 7 := by
      have := nb x
      exact le_trans (card_insert_le _ _) (by have := card_insert_le y (N x); omega)
    apply columns (scopeSimple s B) (l B small) ne
    intro a i
    obtain ⟨u,v⟩ := k a i
    exact ⟨⟨by simp [B],by simp [B,m u],u⟩,by simp [B],by simp [B,m u],v⟩
  intro x y z a h k e
  let B := insert x (insert y (insert z (N x)))
  have small : B.card ≤ 7 := by
    have := nb x
    have := card_insert_le z (N x)
    have := card_insert_le y (insert z (N x))
    exact le_trans (card_insert_le _ _) (by omega)
  have dd : AtMost (scope g B) 4 := fun _ T t => d _ T (fun _ i => (t _ i).2.2)
  have both {v w} (u : v ∈ B) (j : Common g x v w) : Common (scope g B) x v w :=
    ⟨⟨by simp [B],by simp [B,m j.1],j.1⟩,u,by simp [B,m j.1],j.2⟩
  have get {v} (u : v ∈ B) (j : Rich g x v) : Rich (scope g B) x v := by
    obtain ⟨k,a,b,c,i,l,n,t,o,f⟩ := j
    exact ⟨k,_,_,_,both u i,both u l,both u n,t,o,f⟩
  have w := (aligns ⟨scopeSimple s B,dd,l B small⟩).2 (get (by simp [B]) h)
    (get (by simp [B]) k) (both (by simp [B]) e)
  exact ⟨w.1.2.2,w.2.2.2⟩


theorem seven [Fintype V] (s : Simple g) (d : AtMost g 4) (gap : Spaced g 5)
    (poles : Stable g) : Local g 7 ↔ Free g 6 :=
  ⟨fun m => Pack.six s d (alignedSeven s d m) gap poles,fun c => Six.restrict c.possible _⟩

theorem coreStable : Stable Core.G := by
  have t := aligns ⟨Core.simple,Core.degree.1,Core.six.possible⟩
  apply (stable_iff t).mpr
  intro p d x a
  have e := (Core.poor _).mp d
  subst p
  obtain ⟨y,i⟩ := a.1
  have k := (loss_iff t d i).mp a
  have z := (Core.mates _ _).mp i
  have no : ∀ x y : Core.V, x ≠ y → x.val / 3 = y.val / 3 → Core.G x 12 → ¬Core.G y 12 :=
    by decide +kernel
  exact no _ _ z.1 z.2 k.1 k.2

theorem bestColour (q : ℕ) :
    (∀ (V : Type) [Fintype V] (g : V → V → Prop), Simple g → AtMost g 4 →
      Spaced g 5 → Stable g → Avoidable g → Free g q) ↔ 6 ≤ q := by
  constructor
  · intro h
    exact (threshold Core.six Core.noFive q).mp (h _ _ Core.simple Core.degree.1 (Core.spaced 5)
      coreStable Core.six.possible)
  exact fun l _ _ _ s d gap a av => enlarge l (Pack.six s d (aligns ⟨s,d,av⟩) gap a)

theorem bestLocal (k : ℕ) :
    (∀ (V : Type) [Fintype V] (g : V → V → Prop), Simple g → AtMost g 4 →
      Spaced g 5 → Stable g → (Local g k ↔ Avoidable g)) ↔ 7 ≤ k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro l
    exact Eight.no ((h _ _ Eight.simple Eight.degree Eight.spaced Eight.stable).mp
      (fun S t => Eight.sixLocal S (by omega)))
  intro l V _ g s d gap a
  exact ⟨fun m => ((seven s d gap a).mp (fun S t => m S (t.trans l))).possible,
    fun av => Six.restrict av _⟩

end Quartic.Pack
