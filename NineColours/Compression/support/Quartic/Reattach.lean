import Quartic.Install
namespace Quartic.Fan
variable {V : Type} {g K : V → V → Prop} {A : V → Prop}
  {x i j p r a b u v : V} {q : ℕ} {c : V → V → Fin q} {d f : V → Fin q}

theorem square (h : Hub g x) (z : Kept g x c K) (rdy : Ready g x c K A d)
    (l : Palette g x c f) (t : Wing g x i j p) :
    ink g x K A c d f x i = ink g x K A c d f p j ∨
    ink g x K A c d f i p = ink g x K A c d f j x := by
  have prop := clean h z rdy l
  have side (m n : V) (w : Wing g x m n p)
      (o : (¬A m ∧ ¬K n p) ∨ (A m ∧ K n p ∧ d m = c n p)) :
      ink g x K A c d f x m = ink g x K A c d f n p := by
    rw [show ink g x K A c d f x m = spoke A d f m by simp [ink]]
    rcases o with ⟨na,nk⟩|⟨am,k,eq⟩
    · have hit : Hit g x K A m n p := .inl ⟨w,na,nk⟩
      rw [InkSide ⟨w.second,away h.simple w.right,w.out⟩ hit h]
      simp [spoke,na]
    rw [same z k]
    simp [spoke,am,eq]
  rw [← prop.sym t.second,← prop.sym t.right]
  rcases rdy.cover t with e|e|e|e
  · exact .inl (side _ _ t (.inl e))
  · exact .inr (side _ _ t.rev (.inl e)).symm
  · exact .inl (side _ _ t (.inr e))
  exact .inr (side _ _ t.rev (.inr e)).symm

theorem safe (h : Hub g x) (z : Kept g x c K) (rdy : Ready g x c K A d)
    (l : Palette g x c f) : Safe g (ink g x K A c d f) := by
  intro a b u v ab bu uv va au bv
  by_cases e : a = x
  · subst a
    exact square h z rdy l ⟨ab,h.simple.2 _ _ va,bu,h.simple.2 _ _ uv,bv,au.symm⟩
  by_cases k : b = x
  · subst b
    rcases square h z rdy l (i:=u) (j:=a) (p:=v)
      ⟨bu,h.simple.2 _ _ ab,uv,h.simple.2 _ _ va,au.symm,bv.symm⟩ with m|m
    · exact .inr m
    exact .inl m.symm
  by_cases n : u = x
  · subst u
    rcases square h z rdy l (i:=v) (j:=b) (p:=a)
      ⟨uv,h.simple.2 _ _ bu,va,h.simple.2 _ _ ab,bv.symm,au⟩ with m|m
    · exact .inl m.symm
    exact .inr m.symm
  by_cases t : v = x
  · subst v
    rcases square h z rdy l (i:=a) (j:=u) (p:=b)
      ⟨va,h.simple.2 _ _ uv,ab,h.simple.2 _ _ bu,au,bv⟩ with m|m
    · exact .inr m.symm
    exact .inl m
  rcases z.witness ⟨ab,e,k⟩ ⟨bu,k,n⟩ ⟨uv,n,t⟩ ⟨va,t,e⟩ au bv with ⟨w,s,b'⟩|⟨w,s,b'⟩
  · left; rw [same z w,same z s,b']
  right; rw [same z w,same z s,b']

theorem extend [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (z : Kept g x c K) (rdy : Ready g x c K A d) :
    ∃ C : V → V → Fin q, Proper g C ∧ Safe g C ∧ ∀ a b, K a b → C a b = c a b := by
  obtain ⟨f,l⟩ := palette h deg z.proper hq
  exact ⟨_,clean h z rdy l,safe h z rdy l,fun _ _ t => same z t⟩

theorem restrict (old : Free g q) (x : V) : Free (dropAt g x) q := by
  obtain ⟨c,z,l⟩ := old
  exact ⟨c,⟨fun e => z.sym e.1,fun e t => z.inj e.1 t.1⟩,
    fun _ _ _ _ e t m n => l e.1 t.1 m.1 n.1⟩

def Works (g : V → V → Prop) (x : V) (q : ℕ) := ∃ c : V → V → Fin q, ∃ K A d,
    Kept g x c K ∧ Ready g x c K A d

theorem exact_test [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q) :
    Free g q ↔ Works g x q := by
  constructor
  · rintro ⟨c,z,t⟩
    let K := dropAt g x
    have k : Kept g x c K :=
      ⟨⟨fun e => z.sym e.1,fun e l => z.inj e.1 l.1⟩,fun {_ _} e => back h.simple e,fun {_ _} => id,by
        intro a b u v w m n s d e
        exact (t w.1 m.1 n.1 s.1 d e).imp (fun o => ⟨w,n,o⟩) (fun o => ⟨m,s,o⟩)⟩
    -- Old spokes with no opposite match are left free.
    let A (i : V) := ∃ j p, Wing g x i j p ∧ c x i = c j p
    refine ⟨c,K,A,c x,k,fun {_ _} s l _ _ => z.inj s l,?_,?_,?_⟩
    · rintro i _ ⟨j,p,w,e⟩
      exact ⟨j,p,w.right,⟨w.second,away h.simple w.right,w.out⟩,e⟩
    · intro i p s _ l a
      exact l.2.2 (z.inj l.1 (h.simple.2 _ _ s) (a.symm.trans (z.sym s)))
    intro i j p w
    rcases t w.left w.first (h.simple.2 _ _ w.second) (h.simple.2 _ _ w.right)
      w.out.symm w.ne with e|e
    · have a := e.trans (z.sym (h.simple.2 _ _ w.second))
      exact .inr (.inr (.inl ⟨⟨j,p,w,a⟩,⟨w.second,away h.simple w.right,w.out⟩,a⟩))
    have a := (z.sym w.right).trans e.symm
    exact .inr (.inr (.inr ⟨⟨i,p,w.rev,a⟩,⟨w.first,away h.simple w.left,w.out⟩,a⟩))
  rintro ⟨_,_,_,_,k,r⟩
  obtain ⟨f,z,t,_⟩ := extend h deg hq k r
  exact ⟨f,z,t⟩

end Quartic.Fan
