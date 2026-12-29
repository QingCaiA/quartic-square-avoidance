import Quartic.Packets
namespace Quartic
open Finset
namespace Comb

abbrev B (n : ℕ) := Fin (n+1) × Fin 2
abbrev P (n : ℕ) := B n × Fin 2
abbrev V (n : ℕ) := (Fin (n+1) × P n) ⊕ Finset (Fin (n+1))
variable {n : ℕ} {a b c d : B n} {p q u v : P n}

def base (a b : B n) :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
  (a.2 = b.2 ∧ (a.1.val+1+a.2.val = b.1.val ∨ b.1.val+1+a.2.val = a.1.val))

def terminal (p : P n) := p.1.2 = 1 ∧ p.2 = 1

def adj (p q : P n) :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (base p.1 q.1 ∧ p.2 = q.2 ∧ ¬(terminal p ∧ terminal q))

theorem base_s : Simple (base (n := n)) := by
  constructor
  · intro a
    unfold base
    omega
  intro a b w
  unfold base at w ⊢
  omega

theorem adj_s : Simple (adj (n := n)) := by
  constructor
  · intro p h
    exact h.elim (fun e => e.2 rfl) (fun e => base_s.1 _ e.1)
  intro p q h
  exact h.imp (fun e => ⟨e.1.symm,e.2.symm⟩) (fun e => ⟨base_s.2 _ _ e.1,e.2.1.symm,fun t => e.2.2 t.symm⟩)

theorem no_square (h : Quad base a b c d) : False := by
  have apart {x y : B n} (t : x ≠ y) : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_cases e : x.1 = y.1
    · exact .inr fun f => t (Prod.ext e f)
    exact .inl e
  have e := apart h.e
  have f := apart h.f
  have i := h.a
  have j := h.b
  have k := h.c
  have l := h.d
  unfold base at i j k l
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    rcases l with l|l <;> omega

theorem shape (t : Quad adj p q u v) :
    (p.1 = q.1 ∧ u.1 = v.1 ∧ q.2 = u.2 ∧ v.2 = p.2 ∧ p.1 ≠ v.1) ∨
    (p.1 = v.1 ∧ q.1 = u.1 ∧ p.2 = q.2 ∧ u.2 = v.2 ∧ p.1 ≠ q.1) := by
  have skip {x y z : P n} (h : x ≠ z) (a : x.1 = y.1 ∧ x.2 ≠ y.2)
      (b : y.1 = z.1 ∧ y.2 ≠ z.2) : False :=
    h (Prod.ext (a.1.trans b.1) (by omega))
  have ex {x y z t : Fin 2} (w : x ≠ y) (e : y = z) (f : z = t) (g : t = x) :
      False := w (g.symm.trans (f.symm.trans e.symm))
  rcases t.a with a|a
  · have b := t.b.resolve_left (skip t.e a)
    have d := t.d.resolve_left (fun e => skip t.f.symm e a)
    have c := t.c.resolve_right (fun e => ex a.2 b.2.1 e.2.1 d.2.1)
    exact .inl ⟨a.1,c.1,b.2.1,d.2.1,(sep base_s d.1).symm⟩
  rcases t.b with b|b
  · have c := t.c.resolve_left (skip t.f b)
    have d := t.d.resolve_right (fun e => ex b.2 c.2.1 e.2.1 a.2.1)
    exact .inr ⟨d.1.symm,b.1,a.2.1,c.2.1,sep base_s a.1⟩
  rcases t.c with c|c
  · have d := t.d.resolve_left (skip t.e.symm c)
    exact (ex c.2 d.2.1 a.2.1 b.2.1).elim
  have d := t.d.resolve_left (fun e => ex e.2 a.2.1 b.2.1 c.2.1)
  exact (no_square (show Quad base p.1 q.1 u.1 v.1 from
    ⟨a.1,b.1,c.1,d.1,fun h => t.e (Prod.ext h (a.2.1.trans b.2.1)),
      fun h => t.f (Prod.ext h (b.2.1.trans c.2.1))⟩)).elim


noncomputable def put (i : Fin (n+1)) (p : P n) : V n :=
  if p.1.2 = 1 ∧ p.2 = 1 then .inr {i,p.1.1} else .inl (i,p)

def graph (x y : V n) := ∃ i p q, adj p q ∧ x = put i p ∧ y = put i q

variable {i j : Fin (n+1)} {x y z t : V n}

theorem pair_uniq {i j a b : Fin (n+1)} (e : ({i,a} : Finset (Fin (n+1))) = {j,b}) :
    (i = j ∧ a = b) ∨ (i = b ∧ a = j) := by
  have l : i ∈ ({j,b} : Finset (Fin (n+1))) := e ▸ mem_insert_self _ _
  have r : a ∈ ({j,b} : Finset (Fin (n+1))) := e ▸ (by simp : a ∈ ({i,a} : Finset (Fin (n+1))))
  have u : j ∈ ({i,a} : Finset (Fin (n+1))) := e.symm ▸ mem_insert_self _ _
  have v : b ∈ ({i,a} : Finset (Fin (n+1))) :=
    e.symm ▸ (by simp : b ∈ ({j,b} : Finset (Fin (n+1))))
  simp only [mem_insert,mem_singleton] at l r u v
  rcases l with h|h <;> rcases r with k|k <;>
    rcases u with u|u <;> rcases v with v|v <;> omega

theorem overlap (h : put i p = put j q) :
    (i = j ∧ p = q) ∨ (terminal p ∧ terminal q ∧ i = q.1.1 ∧ j = p.1.1) := by
  unfold put at h
  split at h <;> split at h
  · rename_i a b
    rcases pair_uniq (Sum.inr.inj h) with ⟨r,e⟩|⟨r,e⟩
    · exact .inl ⟨r,Prod.ext (Prod.ext e (a.1.trans b.1.symm)) (a.2.trans b.2.symm)⟩
    exact .inr ⟨a,b,r,e.symm⟩
  · contradiction
  · contradiction
  exact .inl (Prod.mk.inj (Sum.inl.inj h))

theorem inject (i : Fin (n+1)) : Function.Injective (put i) := by
  intro p q e
  rcases overlap e with a|⟨a,b,h,k⟩
  · exact a.2
  exact Prod.ext (Prod.ext (k.symm.trans h) (a.1.trans b.1.symm)) (a.2.trans b.2.symm)

theorem simple : Simple (graph (n := n)) := by
  constructor
  · rintro x ⟨i,p,q,h,e,f⟩
    exact sep adj_s h (inject i (e.symm.trans f))
  rintro x y ⟨i,p,q,h,e,f⟩
  exact ⟨i,q,p,adj_s.2 _ _ h,f,e⟩

theorem edge (i : Fin (n+1)) (h : adj p q) : graph (put i p) (put i q) :=
  ⟨_,_,_,h,rfl,rfl⟩

theorem nonpin (h : adj p q) (a : terminal p) : ¬terminal q := by
  intro b
  rcases h with h|h
  · exact h.2 (a.2.trans b.2.symm)
  exact h.2.2 ⟨a,b⟩

theorem single (h : adj p q) (k : adj p u) (a : terminal q) (b : terminal u) : q = u := by
  have column {v : P n} (w : adj p v) (m : terminal v) : p.1.1 = v.1.1 := by
    rcases w with t|t
    · exact congrArg Prod.fst t.1
    rcases t.1 with l|l
    · exact l.1
    exact (t.2.2 ⟨⟨l.1.trans m.1,t.2.1.trans m.2⟩,m⟩).elim
  exact Prod.ext (Prod.ext ((column h a).symm.trans (column k b)) (a.1.trans b.1.symm))
    (a.2.trans b.2.symm)

theorem owner (a : adj p q) (ep : put i p = put j u) (eq : put i q = put j v) :
    i = j := by
  by_contra ne
  exact nonpin a ((overlap ep).resolve_left (fun t => ne t.1)).1
    ((overlap eq).resolve_left (fun t => ne t.1)).1

end Comb
end Quartic

