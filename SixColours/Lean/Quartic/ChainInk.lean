import Quartic.ChainFrame
namespace Quartic
open Finset Triple Growth Exchange
namespace Chain
variable {n : ℕ} {x y a b : V n}

noncomputable def ink (x y : V n) : ℕ × ℕ :=
  if x.2.val+y.2.val = 1 then (0,0) else
    (min x.1.val y.1.val+1,if x.2.val+y.2.val = 2 then 1 else 0)

theorem ink_sym (x y : V n) : ink x y = ink y x := by
  unfold ink
  rw [Nat.add_comm x.2.val,min_comm]

theorem proper : Proper (graph (n := n)) ink := by
  refine ⟨fun {_ _} _ => ink_sym _ _,?_⟩
  intro x y z e f t
  have a := congrArg Prod.fst t
  have b := congrArg Prod.snd t
  unfold ink at a b
  simp only [apply_ite Prod.fst,apply_ite Prod.snd] at a b
  unfold graph core leaf at e f
  split_ifs at a b <;> apply Prod.ext <;> omega

theorem handles (d : diagonal x y) (p : Common graph x y a) (q : Common graph x y b)
    (ne : a ≠ b) : ink x a = ink y b ∨ ink y a = ink x b := by
  have i := three_only d p
  have j := three_only d q
  have t := d.2.2
  have u : x.2 = 0 := Fin.ext d.1
  have v : y.2 = 1 := Fin.ext d.2.1
  rcases i with e|e|e <;> rcases j with f|f|f <;> rw [e,f] at ne ⊢ <;>
    first | exact (ne rfl).elim |
      (simp [ink,A,B,C,u,v,show (2 : Fin 3).val = 2 by rfl,t.symm,
        min_eq_left (show x.1.val ≤ x.1.val+1 by omega),
        min_eq_right (show x.1.val ≤ x.1.val+1 by omega)])

theorem basic (h : Rich graph x y) (p : Quad graph x a y b) :
    ink x a = ink y b ∨ ink a y = ink b x := by
  have i : Common graph x y a := ⟨p.a,simple.2 _ _ p.b⟩
  have j : Common graph x y b := ⟨simple.2 _ _ p.d,p.c⟩
  rw [ink_sym a y,ink_sym b x]
  rcases rich_diag h with t|t
  · exact handles t i j p.f
  exact (handles t i.rev j.rev p.f).symm

theorem safe : Safe (graph (n := n)) ink := by
  intro x y z t a b c d i j
  have p : Quad graph x y z t := ⟨a,b,c,d,i,j⟩
  rcases cover p with h|h
  · exact basic h p
  exact (basic h p.rot).symm.imp_left Eq.symm

variable {F : Edge (V n) → ℕ × ℕ}
def Encoded (F : Edge (V n) → ℕ × ℕ) :=
  (∀ x y, graph x y → F {x,y} = ink x y) ∧ DistinctAt graph F

theorem coded : ∃ F : Edge (V n) → ℕ × ℕ, Encoded F := encode simple proper

theorem lay (h : Encoded F) : Layout graph (Reach (Hop graph F)) := by
  apply track_layout h.2
  intro x y z t a b c d i j
  change F {x,y} = F {z,t} ∨ F {y,z} = F {t,x}
  rw [h.1 _ _ a,h.1 _ _ b,h.1 _ _ c,h.1 _ _ d]
  exact safe a b c d i j

noncomputable def bar (i : Fin (n+1)) : Edge (V n) := {A i,B i}

theorem bar_eq : Function.Injective (bar (n := n)) := by
  intro i j e
  have m : A i ∈ bar j := e ▸ (mem_insert_self _ _ : A i ∈ bar i)
  unfold bar at m
  rw [mem_insert,mem_singleton] at m
  exact m.elim (fun u => (Prod.mk.inj u).1) (fun u => (Prod.mk.inj u).1)

theorem rung (i : Fin (n+1)) : graph (A i) (B i) :=
  .inl ⟨Nat.zero_le _,le_rfl,.inr ⟨show (0 : Fin 3) ≠ 1 by decide,rfl⟩⟩

theorem ink0 (h : Encoded F) (i : Fin (n+1)) : F (bar i) = (0,0) := by
  rw [bar,h.1 _ _ (rung i)]
  rfl

theorem consecutive {i j : Fin (n+1)} (k : i.val+1 = j.val) :
    Quad graph (A i) (B i) (B j) (A j) := by
  have z : i ≠ j := by omega
  refine ⟨rung i,?_,simple.2 _ _ (rung j),?_,fun h => z (Prod.mk.inj h).1,
    fun h => z (Prod.mk.inj h).1⟩
  · exact .inl ⟨le_rfl,le_rfl,.inl ⟨rfl,.inl k⟩⟩
  exact .inl ⟨Nat.zero_le _,Nat.zero_le _,.inl ⟨rfl,.inr k⟩⟩

theorem through (h : Encoded F) (i : Fin (n+1)) :
    Reach (Hop graph F) (bar 0) (bar i) := by
  obtain ⟨i,u⟩ := i
  induction i with
  | zero => exact (hop_equiv _ _).refl _
  | succ i ih =>
    have l : i < n+1 := by omega
    let j : Fin (n+1) := ⟨i,l⟩
    let k : Fin (n+1) := ⟨i+1,u⟩
    have p := consecutive (i := j) (j := k) rfl
    exact (hop_equiv _ _).trans (ih l) (Reach.step (show Hop graph F (bar j) (bar k) from
      ⟨(ink0 h j).trans (ink0 h k).symm,_,_,_,_,p,rfl,pair_comm _ _⟩))

end Chain
end Quartic

