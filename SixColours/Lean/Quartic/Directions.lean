import Quartic.Pages
namespace Quartic
open Finset Growth Exchange
namespace Comb

abbrev Label (n : ℕ) := Fin (n+1) × Finset (B n)
variable {n : ℕ} {i j : Fin (n+1)} {p q u v : P n} {x y z t : V n}

noncomputable def mark (a b : B n) : Finset (B n) :=
  if a = b then ∅ else {a,b}

theorem mark_sym (a b : B n) : mark a b = mark b a := by
  unfold mark
  by_cases m : a = b
  · rw [m]
  rw [if_neg m,if_neg (Ne.symm m),pair_comm]

theorem zero_mark {a b : B n} : mark a b = ∅ ↔ a = b := by
  by_cases h : a = b <;> simp [mark,h]

theorem mark_inj {a b c : B n} (h : mark a b = mark a c) : b = c := by
  by_cases u : a = b
  · exact u.symm.trans (zero_mark.mp (h.symm.trans (zero_mark.mpr u)))
  have v : a ≠ c := fun e => u (zero_mark.mp (h.trans (zero_mark.mpr e)))
  simp only [mark,if_neg u,if_neg v] at h
  have i : b ∈ ({a,c} : Finset (B n)) := h ▸ (by simp : b ∈ ({a,b} : Finset (B n)))
  rw [mem_insert,mem_singleton] at i
  exact i.resolve_left (Ne.symm u)

def Reading (x y : V n) (l : Label n) :=
  ∃ i p q, adj p q ∧ x = put i p ∧ y = put i q ∧ l = (i,mark p.1 q.1)

theorem unique {l m : Label n} (h : Reading x y l) (k : Reading x y m) : l = m := by
  obtain ⟨i,p,q,e,rfl,rfl,rfl⟩ := h
  obtain ⟨j,u,v,_,h,k,rfl⟩ := k
  have eq := owner e h k
  subst j
  rw [inject _ h,inject _ k]

noncomputable def colour (x y : V n) : Label n := by
  classical
  exact if h : ∃ l, Reading x y l then Classical.choose h else (0,∅)

theorem read_pair (i : Fin (n+1)) (h : adj p q) :
    colour (put i p) (put i q) = (i,mark p.1 q.1) := by
  classical
  have w : Reading (put i p) (put i q) (i,mark p.1 q.1) :=
    ⟨_,_,_,h,rfl,rfl,rfl⟩
  have ex : ∃ l, Reading (put i p) (put i q) l := ⟨_,w⟩
  unfold colour
  rw [dif_pos ex]
  exact unique (Classical.choose_spec ex) w

theorem proper : Proper (graph (n := n)) colour := by
  constructor
  · rintro _ _ ⟨i,p,q,a,rfl,rfl⟩
    rw [read_pair i a,read_pair i (adj_s.2 _ _ a),mark_sym]
  rintro _ _ _ ⟨i,p,q,a,rfl,rfl⟩ ⟨j,u,v,b,h,rfl⟩ w
  rw [read_pair i a,h,read_pair j b] at w
  obtain ⟨rfl,c⟩ := Prod.mk.inj w
  have k := inject i h
  subst u
  have eq := mark_inj c
  have e : q.2 = v.2 := by
    rcases a with a|a <;> rcases b with b|b
    · omega
    · exact (sep base_s b.1 (a.1.trans eq)).elim
    · exact (sep base_s a.1 (b.1.trans eq.symm)).elim
    exact a.2.1.symm.trans b.2.1
  rw [show q = v from Prod.ext eq e]

theorem colours (h : Quad graph x y z t) :
    colour x y = colour z t ∧
    ((colour x y).2 = ∅ ↔ (colour y z).2 ≠ ∅) := by
  obtain ⟨i,p,q,u,v,k,rfl,rfl,rfl,rfl⟩ := local_square h
  rw [read_pair i k.a,read_pair i k.b,read_pair i k.c]
  simp only [Prod.mk.injEq,zero_mark,true_and]
  rcases shape k with ⟨a,b,_,_,e⟩|⟨a,b,_,_,e⟩
  · rw [zero_mark.mpr a,zero_mark.mpr b]
    exact ⟨rfl,iff_of_true a (fun h => e (a.trans ((zero_mark.mp h).trans b)))⟩
  rw [a,b,mark_sym v.1 u.1]
  exact ⟨rfl,iff_of_false (by rw [← a,← b]; exact e) (fun h => h (zero_mark.mpr rfl))⟩

theorem safe : Safe (graph (n := n)) colour :=
  fun {_ _ _ _} a b c d e f => .inl (colours ⟨a,b,c,d,e,f⟩).1

theorem possible : Avoidable (graph (n := n)) := ⟨_,colour,proper,safe⟩

def Encoded (F : Edge (V n) → Label n) :=
  (∀ x y, graph x y → F {x,y} = colour x y) ∧ DistinctAt graph F

theorem coded : ∃ F : Edge (V n) → Label n, Encoded F := encode simple proper

variable {F : Edge (V n) → Label n}

theorem both (h : Encoded F) : Parallel graph (Reach (Hop graph F)) := by
  have step {x y z t : V n} (k : Quad graph x y z t) :
      Hop graph F {x,y} {z,t} :=
    ⟨by rw [h.1 _ _ k.a,h.1 _ _ k.c,(colours k).1],_,_,_,_,k,rfl,rfl⟩
  refine ⟨track_layout h.2 ?_,fun {_ _ _ _} k => Reach.step (step k)⟩
  exact fun {_ _ _ _} a b c d e f => .inl (step ⟨a,b,c,d,e,f⟩).1

end Comb
end Quartic

