import Quartic.Tags
namespace Quartic
open Finset
namespace Strip
variable {V : Type} {g : V → V → Prop} {n : ℕ} (L : Strip g n)
  {i j k : ℤ} {b c d : Bool} {x y : V}

structure Window (i : ℤ) : Prop where
  s : Simple g
  h : AtMost g 4
  a : Calm L
  lo : 5 ≤ i
  hi : i+5 < n
  cut : L.Cut i

/-- Each affected edge is listed in one orientation. -/
def Item (i : ℤ) (u v : V) : Prop :=
  (∃ b, u = L.v i b ∧ v = L.v (i+1) b) ∨
  ∃ j k b, Ends i j k ∧ u = L.v j b ∧ L.Extra j b v ∧ L.Tag k v

def Taken (i : ℤ) (u v : V) : Prop := L.Item i u v ∨ L.Item i v u

variable {L}

theorem Taken.flip (e : L.Taken i x y) : L.Taken i y x := Or.symm e

theorem Window.site (w : L.Window i) (l : i-4 ≤ j) (u : j ≤ i+4) : Site n j := by
  have := w.lo
  have := w.hi
  constructor <;> omega

theorem Window.eqcol (w : L.Window i) (l : i-4 ≤ j) (u : j ≤ i+4)
    (v : i-4 ≤ k) (z : k ≤ i+4) (p : L.v j b = L.v k c) : j = k ∧ b = c := by
  obtain ⟨_,_⟩ := w.site l u
  obtain ⟨_,_⟩ := w.site v z
  exact L.inj (by omega) (by omega) (by omega) (by omega) p

theorem Window.item_edge (w : L.Window i) (e : L.Item i x y) : g x y := by
  rcases e with ⟨b,rfl,rfl⟩|⟨_,_,_,_,rfl,f,_⟩
  · exact L.basic w.s (w.site (by omega) (by omega)) (.inr ⟨.inr rfl,rfl⟩)
  exact f.1

theorem Window.edge (w : L.Window i) (e : L.Taken i x y) : g x y :=
  e.elim w.item_edge (fun t => w.s.2 _ _ (w.item_edge t))

theorem Window.leftUnique (w : L.Window i) {z : V}
    (e : L.Item i x y) (f : L.Item i x z) : y = z := by
  rcases e with ⟨b,rfl,rfl⟩|⟨j,k,b,m,rfl,p,_⟩ <;>
    rcases f with ⟨c,r,rfl⟩|⟨t,u,c,q,r,d,_⟩
  · rw [(w.eqcol (by omega) (by omega) (by omega) (by omega) r).2]
  · unfold Ends at q
    have := (w.eqcol (by omega) (by omega) (by omega) (by omega) r).1
    omega
  · unfold Ends at m
    have := (w.eqcol (by omega) (by omega) (by omega) (by omega) r).1
    omega
  unfold Ends at m q
  obtain ⟨rfl,rfl⟩ := w.eqcol (by omega) (by omega) (by omega) (by omega) r
  exact (L.unique w.s w.a w.h (w.site (by omega) (by omega)) p d).2

theorem Window.rightUnique (w : L.Window i) {z : V}
    (e : L.Item i y x) (f : L.Item i z x) : y = z := by
  rcases e with ⟨b,rfl,rfl⟩|⟨j,k,b,m,rfl,p,pk⟩ <;>
    rcases f with ⟨c,rfl,r⟩|⟨t,u,c,q,rfl,d,du⟩
  · rw [(w.eqcol (by omega) (by omega) (by omega) (by omega) r).2]
  · unfold Ends at q
    exact (L.outside w.s w.a (w.site (by omega) (by omega))
      (w.site (by omega) (by omega)) d rfl).elim
  · unfold Ends at m
    exact (L.outside w.s w.a (w.site (by omega) (by omega))
      (w.site (by omega) (by omega)) p r).elim
  by_cases jt : j = t
  · subst t
    unfold Ends at m
    rw [(L.unique w.s w.a w.h (w.site (by omega) (by omega)) p d).1]
  exfalso
  apply w.cut.1
  refine ⟨x,?_⟩
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · contradiction
  · exact ⟨du,pk⟩
  · exact ⟨pk,du⟩
  contradiction

theorem Window.noCross (w : L.Window i) {z : V}
    (e : L.Item i x y) (f : L.Item i z x) : False := by
  obtain ⟨j,b,l,u,rfl⟩ : ∃ j b, i-1 ≤ j ∧ j ≤ i+2 ∧ x = L.v j b := by
    rcases e with ⟨b,rfl,_⟩|⟨t,_,b,m,rfl,_⟩
    · exact ⟨i,b,by omega,by omega,rfl⟩
    unfold Ends at m
    exact ⟨t,b,by omega,by omega,rfl⟩
  rcases f with ⟨c,_,r⟩|⟨t,_,_,m,_,p,_⟩
  · have eq := (w.eqcol (by omega) (by omega) (by omega) (by omega) r).1
    rcases e with ⟨b,ee,_⟩|⟨t,_,b,k,ee,_⟩
    · have := (w.eqcol (by omega) (by omega) (by omega) (by omega) ee).1
      omega
    unfold Ends at k
    have := (w.eqcol (by omega) (by omega) (by omega) (by omega) ee).1
    omega
  unfold Ends at m
  exact L.outside w.s w.a (w.site (by omega) (by omega)) (w.site (by omega) (by omega)) p rfl

theorem Window.matching (w : L.Window i) {z : V}
    (e : L.Taken i x y) (f : L.Taken i x z) : y = z := by
  rcases e with e|e <;> rcases f with f|f
  · exact w.leftUnique e f
  · exact (w.noCross e f).elim
  · exact (w.noCross f e).elim
  exact w.rightUnique e f

end Strip
end Quartic
