import Quartic.RouteChoice

namespace Quartic
open Finset Growth Exchange
namespace Triple
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {x y z a b c : V}
  {D : V → V → V → V → Prop}

theorem ordered (s : Simple g) (p : Quad g x a y b) (q : Quad g x a z c)
    (e : link p = link q) : y = z ∧ b = c := by
  have h : ({a,y} : Edge V) ∈ side (flip (link q)) := by rw [← e,flip_link]; exact first _
  change ({a,y} : Edge V) ∈ ({{a,z},{c,x}} : Finset (Edge V)) at h
  rw [mem_insert,mem_singleton] at h
  have yz := cancel_pair (h.resolve_right (fun m =>
    (pairs m (sep s p.b)).elim (fun k => q.f k.1) (fun k => sep s p.a k.1.symm)))
  subst z
  have j : ({y,b} : Edge V) ∈ side (link q) := by rw [← e]; exact last _
  change ({y,b} : Edge V) ∈ ({{x,a},{y,c}} : Finset (Edge V)) at j
  rw [mem_insert,mem_singleton] at j
  exact ⟨rfl,cancel_pair (j.resolve_left (Ne.symm (corner p s)))⟩

theorem read (s : Simple g) (r : Routing g D) (p : Quad g x a y b) :
    chosen g D (link p) ↔
      (Rich g x y ∧ D x y a b) ∨ (Rich g a b ∧ D a b x y) := by
  constructor
  · intro h
    rcases ends s r h (first p) with ⟨u,v,q,k,l,e⟩|⟨u,v,q,k,l,e⟩
    · obtain ⟨rfl,rfl⟩ := ordered s p q e
      exact .inl ⟨k,l⟩
    obtain ⟨rfl,rfl⟩ := ordered s (p.rev s) q ((reverse_link p s).trans e)
    exact .inr ⟨k,l⟩
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact ⟨_,_,_,_,p,u,v,rfl⟩
  exact ⟨_,_,_,_,p.rev s,u,v,(reverse_link p s).symm⟩

theorem choose_links (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (c : Covered g) (r : Routing g D) : Choice g (chosen g D) := by
  refine ⟨?_,sparse s d u r⟩
  rintro ⟨l,x,a,y,b,p,rfl⟩
  change chosen g D (link p) ↔ ¬chosen g D (flip (link p))
  rw [flip_link,read s r p,read s r p.rot]
  have i : Common g x y a := ⟨p.a,s.2 _ _ p.b⟩
  have j : Common g x y b := ⟨s.2 _ _ p.d,p.c⟩
  have k : Common g a b x := ⟨s.2 _ _ p.a,p.d⟩
  have m : Common g a b y := ⟨p.b,s.2 _ _ p.c⟩
  rcases c p with h|h
  · have no := u p h
    have rev : D y x a b ↔ D x y b a := ⟨r.same h.flip,r.same h⟩
    simp only [no,h,h.flip,rev,false_and,true_and,false_or,or_false]
    exact (r.rules h).xor i j p.f
  have n := u p.rot h
  have t : ¬Rich g x y := fun z => n z.flip
  simp only [n,t,h,false_and,true_and,or_false,false_or]
  exact (r.rules h).xor k m p.e

variable [Fintype V]

theorem build (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (c : Covered g) (nf : NoFour g) : ∃ p : Link g → Prop, Choice g p := by
  obtain ⟨D,r⟩ := routing s d u nf
  exact ⟨_,choose_links s d u c r⟩

theorem small_layout (s : Simple g) (nf : NoFan g) {p : Link g → Prop} (t : Choice g p) :
    Layout g (Together side p) ∧ ∀ e, (cell (Together side p) e).card ≤ 3 := by
  refine ⟨⟨⟨fun _ => .inl rfl,fun m => m.sym,fun m n => Together.trans t.2 m n⟩,?_,?_⟩,
    fun e => ?_⟩
  · intro e f m u
    obtain ⟨_,_,_,_,l,_⟩ := m.resolve_left u
    exact ⟨live_side l,match_class s nf t m u⟩
  · intro i j k l m
    exact (one t m).imp (fun a => Step.join ⟨_,a,first m,last m⟩)
      (fun a => Step.join ⟨_,a,first m.rot,last m.rot⟩)
  obtain ⟨_,_,h,_⟩ := centre t.2 (width s) e
  exact h

theorem paint15 (s : Simple g) (d : AtMost g 4) (nf : NoFan g)
    {p : Link g → Prop} (t : Choice g p) : Free g 15 := by
  have a := (small_layout s nf t).1
  have cut : Peel g (emptyG V) (Together side p) 15 := by
    refine ⟨⟨fun _ i => i,fun _ _ i => i⟩,fun {_ _} h => False.elim h,a.eqv,
      fun {_ _} h ne => ⟨(a.sep h ne).1,fun ⟨_,_,k,_⟩ => k,(a.sep h ne).2⟩,
      fun _ m _ => ?_,fun {_ _ _ _} k => .inr (a.cover k)⟩
    exact frontier s d t m
  exact (peel_iff s cut (by decide)).mpr
    ⟨fun _ _ => 0,⟨fun h => False.elim h,fun h => False.elim h⟩,fun {_ _ _ _} h => False.elim h⟩

theorem classification15 (s : Simple g) (d : AtMost g 4) (u : UniqueSide g)
    (c : Covered g) (h : NoFan g) :
    (Avoidable g ↔ NoFour g) ∧ (Free g 15 ↔ NoFour g) ∧
    (NoFour g → ∃ R, Layout g R ∧ ∀ e, (cell R e).card ≤ 3) := by
  have ex := build s d u c
  have yes (m : NoFour g) : Free g 15 := by
    obtain ⟨_,p⟩ := ex m
    exact paint15 s d h p
  refine ⟨⟨columns s,fun m => (yes m).possible⟩,
    ⟨fun w => columns s w.possible,yes⟩,?_⟩
  intro m
  obtain ⟨_,p⟩ := ex m
  exact ⟨_,small_layout s h p⟩

end Triple
end Quartic

