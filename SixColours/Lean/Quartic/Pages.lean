import Quartic.Comb
namespace Quartic
open Finset
namespace Comb

variable {n : ℕ} {i j k l : Fin (n+1)} {p q u v a b c d : P n}
  {x y z t : V n}

theorem fixed (np : ¬terminal p) (e : put i p = put j q) : i = j ∧ p = q :=
  (overlap e).resolve_right fun h => np h.1

theorem same_page (e : adj p q) (f : adj u v) (h : adj a b) (g : adj c d)
    (r : put i q = put j u) (s : put j v = put k a)
    (w : put k b = put l c) (m : put l d = put i p)
    (ne : put i q ≠ put k b) : i = j := by
  by_contra bad
  obtain ⟨t1,t2,_⟩ := (overlap r).resolve_left (fun h => bad h.1)
  obtain ⟨rfl,rfl⟩ := fixed (nonpin f t2) s
  have ip : ¬terminal b := by
    intro hb
    have eq := single (adj_s.2 _ _ f) h t2 hb
    exact ne (r.trans (congrArg _ eq))
  obtain ⟨rfl,rfl⟩ := fixed ip w
  exact bad (fixed (nonpin (adj_s.2 _ _ e) t1) m.symm).1

theorem local_square (t0 : Quad graph x y z t) :
    ∃ i p q u v, Quad adj p q u v ∧ x = put i p ∧ y = put i q ∧
      z = put i u ∧ t = put i v := by
  obtain ⟨i,p,q,e,hx,hy⟩ := t0.a
  obtain ⟨j,u,v,f,hy',hz⟩ := t0.b
  obtain ⟨k,a,b,h,hz',ht⟩ := t0.c
  obtain ⟨l,c,d,g,ht',hx'⟩ := t0.d
  have r := hy.symm.trans hy'
  have s := hz.symm.trans hz'
  have w := ht.symm.trans ht'
  have m := hx'.symm.trans hx
  have eq := same_page e f h g r s w m (by rw [← hy,← ht]; exact t0.f)
  have eq' := same_page f h g e s w m r (by rw [← hz,← hx']; exact t0.e.symm)
  have eq'' := same_page h g e f w m r s (by rw [← ht,← hy]; exact t0.f.symm)
  subst j k l
  have v1 := inject i r
  have v2 := inject i s
  have v3 := inject i w
  have v4 := inject i m
  subst u a c d
  refine ⟨i,p,q,v,b,⟨e,f,h,g,?_,?_⟩,hx,hy,hz,ht⟩
  · intro eq
    exact t0.e (hx.trans ((congrArg _ eq).trans hz.symm))
  intro eq
  exact t0.f (hy.trans ((congrArg _ eq).trans ht.symm))

noncomputable def other (c : Fin 2) : Fin 2 := ⟨1-c.val,by omega⟩

theorem diff (c : Fin 2) : c ≠ other c := by
  intro h
  have e := congrArg Fin.val h
  unfold other at e
  simp only at e
  omega

theorem other_eq {b c : Fin 2} (e : b ≠ c) : c = other b := by
  have h := diff b
  omega

noncomputable def vertical (p : P n) : P n := (p.1,other p.2)
noncomputable def tooth (p : P n) : P n := ((p.1.1,other p.1.2),p.2)

noncomputable def inner (i : Fin (n+1)) (p : P n) :=
  ({put i (vertical p),put i (tooth p)} : Finset (V n))

noncomputable def gap (p : P n) : ℤ := 1+p.1.2.val

noncomputable def line (p : P n) (k : ℤ) : P n :=
  ((Tube.col n (p.1.1.val+k),p.1.2),p.2)

theorem local_deg (e : adj p q) (i : Fin (n+1)) :
    put i q ∈ inner i p ∨ (¬terminal p ∧
      (put i q = put i (line p (gap p)) ∨ put i q = put i (line p (-gap p)))) := by
  rcases e with ⟨a,b⟩|⟨⟨a,b⟩|⟨a,h⟩,c,d⟩
  · left
    rw [show q = vertical p from Prod.ext a.symm (other_eq b)]
    exact mem_insert_self _ _
  · left
    rw [show q = tooth p from Prod.ext (Prod.ext a.symm (other_eq b)) c.symm]
    exact mem_insert_of_mem (mem_singleton_self _)
  right
  refine ⟨fun w => d ⟨w,⟨a.symm.trans w.1,c.symm.trans w.2⟩⟩,?_⟩
  rcases h with m|m
  · left
    have t := Tube.val (n := n) (i := (p.1.1.val : ℤ)+gap p) (by unfold gap; omega) (by unfold gap; omega)
    exact congrArg _ (show q = line p (gap p) from
      Prod.ext (Prod.ext (Fin.ext (by unfold line; simp only; unfold gap at *; omega)) a.symm) c.symm)
  right
  have t := Tube.val (n := n) (i := (p.1.1.val : ℤ)+(-gap p)) (by unfold gap; omega) (by unfold gap; omega)
  exact congrArg _ (show q = line p (-gap p) from
    Prod.ext (Prod.ext (Fin.ext (by unfold line; simp only; unfold gap at *; omega)) a.symm) c.symm)

theorem bound : AtMost (graph (n := n)) 4 := by
  intro x S h
  by_cases w : S.Nonempty
  · obtain ⟨y,m⟩ := w
    obtain ⟨i,p,q,e,rfl,_⟩ := h y m
    have low (j : Fin (n+1)) (v : P n) : (inner j v).card ≤ 2 := card_le_two
    by_cases t : terminal p
    · let u : P n := ((i,1),1)
      apply le_trans _ ((card_union_le (inner i p) (inner p.1.1 u)).trans
        (Nat.add_le_add (low _ _) (low _ _)))
      apply card_le_card
      intro z l
      obtain ⟨j,a,b,k,v,rfl⟩ := h z l
      rcases overlap v with ⟨rfl,rfl⟩|⟨_,t',hi,rfl⟩
      · exact mem_union_left _ ((local_deg k i).resolve_right fun c => c.1 t)
      have eq : a = u := Prod.ext (Prod.ext hi.symm t'.1) t'.2
      exact mem_union_right _ (eq ▸ ((local_deg k _).resolve_right fun c => c.1 t'))
    let T : Finset (V n) := {put i (line p (gap p)),put i (line p (-gap p))}
    apply le_trans _ ((card_union_le (inner i p) T).trans
      (Nat.add_le_add (low _ _) (show T.card ≤ 2 from card_le_two)))
    apply card_le_card
    intro z l
    obtain ⟨j,a,b,k,v,rfl⟩ := h z l
    obtain ⟨rfl,rfl⟩ := fixed t v
    rcases local_deg k i with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (by simpa only [T,mem_insert,mem_singleton] using l.2)
  rw [not_nonempty_iff_eq_empty.mp w]
  simp

end Comb
end Quartic

