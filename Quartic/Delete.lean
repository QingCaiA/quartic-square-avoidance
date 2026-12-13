import Quartic.Compress
namespace Quartic
open Finset
variable {V : Type} {g r : V → V → Prop} {x y z w : V}

theorem Frame.down (f : Frame g) (s : Simple r) (sub : Below r g) : Frame r := by
  have down {v} (h : Small g v) : Small r v := fun {_ _ _} a b c => h (sub a) (sub b) (sub c)
  refine ⟨s,fun a T t => f.deg a T (fun _ h => sub (t _ h)),?_,?_⟩
  · intro a b c d q
    have h : Quad g a b c d := ⟨sub q.a,sub q.b,sub q.c,sub q.d,q.e,q.f⟩
    exact (f.cf h).imp down (Or.imp down (Or.imp down down))
  · intro a b d T t
    exact f.nf d T (fun z h => ⟨sub (t z h).1,sub (t z h).2⟩)

def Cut (g : V → V → Prop) (a b x y : V) :=
  g x y ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a))

theorem cut_simple (h : Simple g) (x y) : Simple (Cut g x y) := by
  refine ⟨fun _ l => h.1 _ l.1,?_⟩
  rintro a b ⟨e,k⟩
  exact ⟨h.2 _ _ e,fun w => k (w.elim (fun q => Or.inr q.symm) (fun q => Or.inl q.symm))⟩

theorem away_edges (h : Simple g) (s : Quad g x y z w) :
    Cut g x y y z ∧ Cut g x y w x ∧ Cut g x y z w := by
  refine ⟨⟨s.b,?_⟩,⟨s.d,?_⟩,⟨s.c,?_⟩⟩
  · exact fun e => e.elim (fun u => (sep h s.a) u.1.symm) (fun u => s.e u.2.symm)
  · exact fun e => e.elim (fun u => (sep h s.a) u.2) (fun u => s.f u.1.symm)
  · exact fun e => e.elim (fun u => s.e u.1.symm) (fun u => (sep h s.b) u.1.symm)

private theorem fresh (h : Simple g) (xy : g x y) (a : Small g x) (b : Small g y)
    {c : V → V → Fin 13} (p : Proper (Cut g x y) c) :
    ∃ k, (∀ u, Cut g x y x u → k ≠ c x u) ∧ (∀ v, Cut g x y y v → k ≠ c y v) ∧
      ∀ z w, Quad g x y z w → k = c z w := by
  classical
  have yx := h.2 _ _ xy
  have nx {u} (e : Cut g x y x u) : u ≠ y := fun k => e.2 (Or.inl ⟨rfl,k⟩)
  have ny {u} (e : Cut g x y y u) : u ≠ x := fun k => e.2 (Or.inr ⟨rfl,k⟩)
  by_cases k : ∃ z w, Quad g x y z w
  · obtain ⟨z,w,s⟩ := k
    obtain ⟨yz,wx,zw⟩ := away_edges h s
    have rev := (cut_simple h x y).2
    have atx {u} (e : Cut g x y x u) : u = w :=
      (a xy (h.2 _ _ s.d) e.1 s.f).resolve_left (nx e)
    have aty {u} (e : Cut g x y y u) : u = z :=
      (b yx s.b e.1 s.e).resolve_left (ny e)
    refine ⟨c z w,?_,?_,?_⟩
    · intro u e
      rw [atx e,p.sym zw,← p.sym wx]
      exact fun eq => s.e (p.inj wx (rev _ _ zw) eq.symm)
    · intro u e
      rw [aty e,p.sym yz]
      exact fun eq => s.f (p.inj (rev _ _ yz) zw eq.symm)
    · intro i j t
      obtain ⟨l,r,_⟩ := away_edges h t
      rw [aty l,atx (rev _ _ r)]
  have val (v : V) (one : ∀ u w, Cut g x y v u → Cut g x y v w → w = u) :
      ∃ i, ∀ w, Cut g x y v w → c v w = i := by
    by_cases ne : ∃ u, Cut g x y v u
    · obtain ⟨u,e⟩ := ne
      exact ⟨c v u,fun w t => congrArg _ (one u w e t)⟩
    exact ⟨0,fun w t => (ne ⟨w,t⟩).elim⟩
  obtain ⟨i,hi⟩ := val x (fun _ _ e t => (a xy e.1 t.1 (nx e).symm).resolve_left (nx t))
  obtain ⟨j,hj⟩ := val y (fun _ _ e t => (b yx e.1 t.1 (ny e).symm).resolve_left (ny t))
  have small : ({i,j} : Finset (Fin 13)).card < (univ : Finset (Fin 13)).card :=
    lt_of_le_of_lt card_le_two (by simp)
  have ns : ¬ (univ : Finset (Fin 13)) ⊆ {i,j} :=
    fun t => (not_le_of_gt small) (card_le_card t)
  obtain ⟨l,_,out⟩ := Finset.not_subset.mp ns
  rw [mem_insert,mem_singleton] at out
  exact ⟨l,fun u e eq => out (Or.inl (eq.trans (hi u e))),
    fun u e eq => out (Or.inr (eq.trans (hj u e))),fun a b s => (k ⟨a,b,s⟩).elim⟩

theorem put_back (h : Simple g) (xy : g x y) (a : Small g x) (b : Small g y)
    (ok : Free (Cut g x y) 13) : Free g 13 := by
  classical
  obtain ⟨c,p,s⟩ := ok
  obtain ⟨k,kx,ky,hit⟩ := fresh h xy a b p
  let F (u v : V) := if Cut g x y u v then c u v else k
  have keep {u v} (e : Cut g x y u v) : F u v = c u v := if_pos e
  have miss {u v} (e : g u v) (n : ¬ Cut g x y u v) :
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
    Classical.byContradiction fun d => n ⟨e,d⟩
  have sy {u v} (e : g u v) : F u v = F v u := by
    by_cases m : Cut g x y u v
    · rw [keep m,keep ((cut_simple h x y).2 _ _ m),p.sym m]
    rw [show F u v = k from if_neg m,show F v u = k from
      if_neg (fun t => m ((cut_simple h x y).2 _ _ t))]
  have main {u v i j} (q : Quad g u v i j) (n : ¬ Cut g x y u v) :
      F u v = F i j := by
    rw [show F u v = k from if_neg n]
    rcases miss q.a n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [keep (away_edges h q).2.2,hit _ _ q]
    rw [sy q.c,keep (away_edges h (q.rev h)).2.2,hit _ _ (q.rev h)]
  refine ⟨F,⟨fun e => sy e,?_⟩,?_⟩
  · intro u v t l r eq
    by_cases m : Cut g x y u v <;> by_cases j : Cut g x y u t
    · rw [keep m,keep j] at eq
      exact p.inj m j eq
    · rw [keep m,show F u t = k from if_neg j] at eq
      rcases miss r j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (kx _ m eq.symm).elim
      · exact (ky _ m eq.symm).elim
    · rw [keep j,show F u v = k from if_neg m] at eq
      rcases miss l m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (kx _ j eq).elim
      · exact (ky _ j eq).elim
    have ne := sep h xy
    rcases miss l m with ⟨f,i⟩|⟨f,i⟩ <;> rcases miss r j with ⟨q,d⟩|⟨q,d⟩ <;>
      first | exact i.trans d.symm | exact (ne (f.symm.trans q)).elim | exact (ne (q.symm.trans f)).elim
  · intro u v i j l r q t ne nd
    let m : Quad g u v i j := ⟨l,r,q,t,ne,nd⟩
    by_cases e : Cut g x y u v
    · by_cases d : Cut g x y v i
      · by_cases j' : Cut g x y i j
        · by_cases k' : Cut g x y j u
          · rw [keep e,keep d,keep j',keep k']
            exact s e d j' k' ne nd
          exact Or.inr (main m.rot.rot.rot k').symm
        exact Or.inl (main m.rot.rot j').symm
      exact Or.inr (main m.rot d)
    exact Or.inl (main m e)

theorem core_palette [Fintype V] (f : Frame g) : Free g 13 := by
  classical
  suffices ∀ n (r : V → V → Prop), (edges r).card = n → Frame r → Free r 13 by
    exact this _ g rfl f
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r size fr
    by_cases sep' : Separated r
    · exact separated_palette fr sep'
    unfold Separated at sep'
    push_neg at sep'
    obtain ⟨a,b,e,sa,sb⟩ := sep'
    have sm : edges (Cut r a b) ⊂ edges r := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨{a,b},ed.mpr ⟨a,b,e,rfl⟩,?_⟩
      · intro t ht
        obtain ⟨x,y,u,rfl⟩ := ed.mp ht
        exact ed.mpr ⟨x,y,u.1,rfl⟩
      · intro h
        exact ((live_pair (cut_simple fr.sg a b)).mp (ed.mp h)).2 (Or.inl ⟨rfl,rfl⟩)
    exact put_back fr.sg e sa sb (ih _ (size ▸ card_lt_card sm) _ rfl
      (fr.down (cut_simple fr.sg a b) (fun {_ _} i => i.1)))

end Quartic
