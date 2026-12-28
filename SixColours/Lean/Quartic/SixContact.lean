import Quartic.SixPlan

namespace Quartic.Six
open Finset B1 B1.Blocks
variable {V A : Type} {g : V → V → Prop} {x y z a b : V}
  {r : Blocks g} {w : A → V} {i j l n : A}

structure Contacts (r : Blocks g) (w : A → V) : Prop where
  bound : ∀ S : Finset A, S.card ≤ 4
  apart : ∀ ⦃i j⦄, r.C (w i) = r.C (w j) → i = j
  free : ∀ ⦃i a⦄, g (w i) a → a ∈ r.C (w i)

def Arrow (r : Blocks g) (w : A → V) (i j : A) : Prop :=
  ∃ z, r.Outer (w i) z ∧ r.C (w j) = r.D z

theorem sameFar (p : r.Outer x a) (q : r.Outer y b) (e : r.C a = r.C b) :
    r.C x = r.C y := by
  obtain ⟨u,j,k⟩ := r.turn p
  obtain ⟨v,l,m⟩ := r.turn q
  rw [← k,← m,r.outer_unique (r.outer_change j e) l]

theorem Contacts.noCenter (c : Contacts r w) (i : A) : ¬r.Center (w i) := by
  intro m
  obtain ⟨_,e,l,_⟩ := r.occupied m
  exact l (c.free e)

theorem Contacts.shape (c : Contacts r w) (d : i ≠ j)
    (h : g (w i) z) (k : g (w j) z) :
    (r.Outer (w i) z ∧ r.C (w j) = r.D z) ∨
    (r.Outer (w j) z ∧ r.C (w i) = r.D z) := by
  classical
  have m := c.free h
  have n := c.free k
  have test {i : A} (_l : z ∈ r.C (w i)) (e : w i ∈ r.C z) : r.C (w i) = r.D z :=
    Classical.byContradiction fun a => c.noCenter _ (r.receives (show r.Outer z (w i) from ⟨e,a⟩))
  by_cases t : w i ∈ r.C z
  · have o := test m t
    exact .inr ⟨⟨n,fun f => d (c.apart (o.trans (r.opposite f).2.2))⟩,o⟩
  have v : w j ∈ r.C z := by
    by_contra a
    have := r.spare (r.v.s.2 _ _ h) t (r.v.s.2 _ _ k) a
    exact d (c.apart (congrArg r.C this))
  exact .inl ⟨r.asymm m t,test n v⟩

variable [DecidableEq V]

theorem port (p : r.Outer x a) (q : r.Outer y b)
    (u : r.U x = r.U y) (v : r.U a = r.U b) : r.C x = r.C y := by
  rcases r.inU u with e|e
  · exact e
  rcases r.inU v.symm with f|f
  · exact sameFar p q f.symm
  obtain ⟨t,j,k⟩ := r.turn p
  obtain ⟨m,hm,n,hn,d,_,_,im,jn⟩ := r.outer_two (r.outer_change p k.symm)
  have yt : r.C y = r.D t := by rw [r.sameD k]; exact (r.opposite e).2.2.symm
  have ib : b ∈ r.C m := by rw [im,← yt]; exact q.1
  have nb : b ∈ r.C n := by rw [jn,← yt]; exact q.1
  have ua := r.different p
  have tb : t ≠ b := fun l => ua ((r.sameU k).symm.trans ((congrArg r.U l).trans v.symm))
  have ma : m ≠ a := fun l => p.2 (by rw [← l,im,r.sameD k])
  have na : n ≠ a := fun l => p.2 (by rw [← l,jn,r.sameD k])
  have rich : Triple.Rich g t b :=
    ⟨tb,m,n,a,⟨r.edge hm,r.v.s.2 _ _ (r.edge ib)⟩,
     ⟨r.edge hn,r.v.s.2 _ _ (r.edge nb)⟩,⟨r.v.s.2 _ _ (r.edge j.1),
     r.edge (r.opposite f).1⟩,d,ma,na⟩
  exact (ua ((r.sameU k).symm.trans ((r.sameU (r.richEq rich)).trans v.symm))).elim

theorem contactFlow (c : Contacts r w) : Flow r.Adj (fun i => r.U (w i)) (Arrow r w) := by
  refine ⟨r.simple,r.degree,c.bound,?_,?_,?_,?_,?_⟩
  · rintro i j ⟨z,o,h⟩
    exact ⟨_,_,o,rfl,r.oppU h⟩
  · rintro i j l ⟨z,o,h⟩ ⟨y,t,k⟩
    exact c.apart (h.trans ((congrArg r.D (r.outer_unique o t)).trans k.symm))
  · rintro i j l ⟨z,o,h⟩ ⟨y,t,k⟩
    exact c.apart (sameFar o t ((r.opposite h).2.2.symm.trans (r.opposite k).2.2))
  · rintro i j l n ⟨z,o,h⟩ ⟨y,t,k⟩ e f
    exact c.apart (port o t e ((r.oppU h).trans (f.trans (r.oppU k).symm)))
  rintro i j l ⟨z,o,h⟩ ⟨y,t,k⟩ e
  obtain ⟨a,m,n⟩ := r.turn o
  have ex := port m t (r.oppU h) ((r.sameU n).trans (e.trans (r.oppU k).symm))
  exact r.other (r.opposite h).2.1 ex.symm

end Quartic.Six

