import Quartic.SixFaces
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z a b i j : V} {r : Six.Rows g p}
  {J : Prop} {f : V → Fin 6} {L : r.Latin}

def Latin.Excludes (L : r.Latin) (x : V) (t : Fin 6) := ∀ i, L.rgb (r.U x) i ≠ t

theorem Latin.Excludes.val {t} (d : L.Excludes x t) (y : V) : L.dye x y ≠ t := d _

structure Bridge (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) (L : r.Latin) : Prop where
  sp : r.Spine J f
  zero : ∀ X, ∃ i, L.rgb X i = 0
  pair : ∀ ⦃x y⦄, r.Reg x → r.Reg y → r.Pin x y → L.dye x y = L.dye y x
  outer : ∀ ⦃x y⦄, r.Reg x → r.Fork y → r.Pin x y → L.dye x y = r.gate J f y
  reg : ∀ ⦃x y⦄, r.Reg x → r.Reg y → r.Dart x y → L.Excludes y (L.dye x y)
  fromF : ∀ ⦃x y⦄, r.Fork x → r.Reg y → r.Dart x y → L.Excludes y (r.sent J f x)
  toF : ∀ ⦃x y z⦄, r.Reg x → r.Fork y → r.Dart x y → z ∈ r.C y → r.forkInk J f y z ≠ L.dye x y
  middle : ∀ ⦃x a b y⦄, r.Gap x y → r.ViaO x a b y → L.Excludes x (L.dye a b)
  bend : ∀ ⦃x a b y⦄, r.Gap x y → r.ViaF x a b y →
    L.dye x a = L.dye y b ∨ L.Excludes x (r.sent J f a)
  clash : ∀ ⦃X Y⦄, r.Mixed X → r.Mixed Y → X ≠ Y → J
  tips : ∀ ⦃x a z⦄, r.Inside x a → ¬r.Center x → ¬r.Center a → r.Outer x z → L.dye x a = 0
  miss : ∀ ⦃x⦄, r.Weak x → L.Excludes x (f x)
  close : ∀ ⦃x y a⦄, r.Weak x → r.Weak y → r.Dart x a → r.Inside y a → L.dye x a = f y

noncomputable def raw (r : Six.Rows g p) (J : Prop) (f : V → Fin 6) (L : r.Latin)
    (x y : V) : Fin 6 := by
  classical
  exact if r.Reg x then L.dye x y else r.forkInk J f x y

theorem rawR (J f) (L : r.Latin) (n : r.Reg x) (y : V) : r.raw J f L x y = L.dye x y := by
  simp only [raw,if_pos n]
theorem rawF (J f) (L : r.Latin) (n : r.Fork x) (y : V) : r.raw J f L x y = r.forkInk J f x y := by
  simp only [raw,if_neg n.2]

namespace Bridge
variable (s : r.Bridge J f L)
include s

theorem pin (o : r.Pin x y) : r.raw J f L x y = r.raw J f L y x := by
  by_cases nx : r.Reg x
  · rw [rawR _ _ _ nx]
    by_cases ny : r.Reg y
    · rw [rawR _ _ _ ny]; exact s.pair nx ny o
    have m : r.Fork y := ⟨o.flip.live,ny⟩
    rw [rawF _ _ _ m,o.flip.ink]; exact s.outer nx m o
  have n : r.Fork x := ⟨o.live,nx⟩
  rw [rawF _ _ _ n,o.ink]
  by_cases ny : r.Reg y
  · rw [rawR _ _ _ ny]; exact (s.outer ny n o.flip).symm
  have m : r.Fork y := ⟨o.flip.live,ny⟩
  rw [rawF _ _ _ m,o.flip.ink]
  simp [gate,s.sp.barrier n m o.1]

theorem away (k : z ∈ r.C y) (o : r.Dart x y) : r.raw J f L y z ≠ r.raw J f L x y := by
  by_cases nx : r.Reg x
  · rw [rawR _ _ _ nx]
    by_cases ny : r.Reg y
    · rw [rawR _ _ _ ny]; exact (s.reg nx ny o).val _
    have m : r.Fork y := ⟨o.2.2,ny⟩
    rw [rawF _ _ _ m]; exact s.toF nx m o k
  have n : r.Fork x := ⟨r.np o.1,nx⟩
  rw [rawF _ _ _ n,o.ink]
  by_cases ny : r.Reg y
  · rw [rawR _ _ _ ny]; exact (s.fromF n ny o).val _
  have m : r.Fork y := ⟨o.2.2,ny⟩
  rw [rawF _ _ _ m]; exact s.sp.across n m o k

theorem requests : r.Requests (r.raw J f L) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y d
    rw [rawR _ _ _ d.1,rawR _ _ _ d.rev.1]; exact L.sym d
  · intro x a b y k e o _
    rw [rawR _ _ _ e.reg,rawR _ _ _ o.t.1]
    exact (s.middle e o).val _
  · intro x a b y k e o ne _
    rw [rawR _ _ _ e.reg,rawR _ _ _ e.rev.reg] at ne
    rw [rawR _ _ _ e.reg,rawF _ _ _ o.fork,o.j.ink]
    exact ((s.bend e o).resolve_left ne).val _
  · intro x a b y k e o _ _
    rw [rawR _ _ _ e.rev.reg,rawF _ _ _ o.fork,o.j.ink]
    have n := s.fromF o.fork o.t.rev.1 o.j
    have m : L.Excludes y (r.sent J f a) := by unfold Latin.Excludes; rw [o.t.eq]; exact n
    exact m.val _
  · intro x a b y i j e o d
    have j0 := s.clash (d.reverseMixed e.rev o) (o.reverseMixed e d) (o.far e)
    rw [rawF _ _ _ o.fork,rawF _ _ _ d.fork,o.j.ink,d.j.ink]
    simp only [sent,if_pos j0]
  intro x a b y i j e d o l t m
  rw [rawR _ _ _ e.reg,rawR _ _ _ e.rev.reg,s.tips o e.free d.free t.outer]
  rcases m with n|⟨u,v⟩
  · exact (s.tips l e.rev.free d.rev.free n.outer).symm
  obtain ⟨z,k,_⟩ := u
  obtain ⟨q,w⟩ := r.extOpp v.rev.1 k v.rev.2
  exact (s.tips l e.rev.free d.rev.free w).symm

theorem free [Fintype V] : Free g 6 := by
  suffices r.Draft (r.raw J f L) f from this.free L (fun {_} => rawR _ _ _) s.zero
  refine ⟨s.requests,?_,?_,?_,fun {_ _ _} => s.away,?_,s.sp.inj,?_,?_⟩
  · intro x y i j
    by_cases n : r.C y = r.D x
    · exact s.requests.inside ⟨r.regOf i n,n⟩
    exact s.pin ⟨⟨i,n⟩,j⟩
  · intro x y z i j e
    by_cases n : r.Reg x
    · rw [rawR _ _ _ n,rawR _ _ _ n] at e; exact L.inj n i j e
    have m : r.Fork x := ⟨r.np i,n⟩
    rw [rawF _ _ _ m,rawF _ _ _ m] at e; exact s.sp.proper m i j e
  · intro x y a b d e i j n
    by_cases o : r.Reg x
    · simp only [rawR J f L o,rawR J f L (r.regSame o e)]
      exact L.diag o d e i j n
    have m : r.Fork x := ⟨r.np i,o⟩
    simp only [rawF J f L m,rawF J f L (r.forkSame m e)]
    exact Spine.diag m d e i j n
  · intro x i; rw [rawF _ _ _ (s.sp.fork i),forkP]
  · intro x y i _; rw [rawR _ _ _ i.reg]; exact (s.miss i).val _
  intro x y a i j d t
  left; rw [rawR _ _ _ i.reg]; exact s.close i j d t

end Bridge
end Quartic.Six.Rows

