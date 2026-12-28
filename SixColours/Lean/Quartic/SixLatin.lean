import Quartic.SixEnds
namespace Quartic.Six.Rows
open Finset B1
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x y z a b : V} {r : Six.Rows g p}

noncomputable def mix (a b : Fin 3) : Fin 3 := ⟨symb a b,Nat.mod_lt _ (by decide)⟩
noncomputable def twist (i : Prop) (k : Fin 3) : Fin 3 := by
  classical
  exact if i then (if k = 2 then 2 else if k = 1 then 0 else 1) else k
noncomputable def tri (a b c : Fin 6) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem triInj {a b c} (i : a ≠ b) (j : a ≠ c) (k : b ≠ c) :
    Function.Injective (tri a b c) := by
  intro x y e; fin_cases x <;> fin_cases y <;>
    first | rfl | simp [tri,i,j,k,i.symm,j.symm,k.symm] at e

theorem triMiss {a b c d} (i : a ≠ d) (j : b ≠ d) (k : c ≠ d) (z : Fin 3) :
    tri a b c z ≠ d := by unfold tri; split_ifs <;> assumption

theorem twInj (i : Prop) : Function.Injective (twist i) := by
  classical
  unfold twist
  by_cases a : i <;> simp only [a,if_true,if_false] <;> unfold Function.Injective <;> decide

theorem tw2 (i : Prop) : twist i 2 = 2 := by simp [twist]
theorem tw0 (i : Prop) (d : ¬i) (x : Fin 3) : twist i x = x := by simp [twist,d]
theorem tw1 (i : Prop) (d : i) : twist i 1 = 0 := by simp [twist,d]
theorem twflip (i : Prop) (d : i) : twist i 0 = 1 := by simp [twist,d]

structure Latin (r : Six.Rows g p) where
  k : V → Fin 3
  t : V → V → Fin 3
  lab : r.Labels k t
  flip : Finset V → Prop
  rgb : UnitId V → Fin 3 → Fin 6
  distinct : ∀ x, r.Reg x → Function.Injective (rgb (r.U x))

namespace Latin
variable (s : r.Latin)
noncomputable def row (x : V) : Fin 3 := twist (s.flip (r.C x)) (s.k x)
noncomputable def num (x y : V) : Fin 3 := twist (s.flip (r.D x)) (s.t x y)
noncomputable def dye (x y : V) : Fin 6 := s.rgb (r.U x) (mix (s.row x) (s.num x y))

theorem inside (i : r.Inside x y) : s.dye x y = s.rgb (r.U x) (mix (s.row x) (s.row y)) := by
  rw [dye,num,show s.row y = twist (s.flip (r.D x)) (s.k y) by rw [row,i.2],
    s.lab.own i.1 i.2]

theorem outer (n : r.Reg x) (i : r.Outer x y) : s.dye x y = s.rgb (r.U x) (mix (s.row x) 2) := by
  rw [dye,num,s.lab.over n i,tw2]

theorem center (n : r.Reg x) (c : r.Center x) : s.row x = twist (s.flip (r.C x)) 1 := by
  rw [row,s.lab.pin n c]

theorem point (n : r.Reg x) (i : r.Dart x y) : s.row x = twist (s.flip (r.C x)) 0 := by
  rw [row,s.lab.tip n i.outer i.2.2 i.2.1]

theorem sym (i : r.Inside x y) : s.dye x y = s.dye y x := by
  rw [s.inside i,s.inside i.rev,i.eq]
  exact congrArg _ ((by decide : ∀ a b, mix a b = mix b a) _ _)

theorem inj (n : r.Reg x) (a : y ∈ r.C x) (b : z ∈ r.C x) (e : s.dye x y = s.dye x z) : y = z := by
  have ar : ∀ i j l, mix i j = mix i l → j = l := by decide
  exact s.lab.col n a b (twInj _ (ar _ _ _ (s.distinct _ n e)))

theorem diag (n : r.Reg x) (d : x ≠ y) (e : r.C x = r.C y) (i : a ∈ r.C x) (j : b ∈ r.C x)
    (l : a ≠ b) : s.dye x a = s.dye y b ∨ s.dye x b = s.dye y a := by
  have rne : s.row x ≠ s.row y := by
    unfold row; rw [e]; exact fun o => s.lab.row n e d (twInj _ o)
  have cne : s.num x a ≠ s.num x b := fun o => l (s.lab.col n i j (twInj _ o))
  have same : s.num x = s.num y := by unfold num; rw [r.sameD e,s.lab.sync e]
  have ar : ∀ i j u w, i ≠ j → u ≠ w →
      mix i u = mix j w ∨ mix i w = mix j u := by decide
  unfold dye
  rw [← r.sameU e,← same]
  exact (ar _ _ _ _ rne cne).imp (congrArg _) (congrArg _)

end Latin

theorem endPlan (i : r.End x) (l : ¬ r.U x = r.U z) (j : r.End z) (no : ¬ r.Adj (r.U x) (r.U z)) :
    ∃ a b, r.Inside x a ∧ r.Pin a b ∧ r.U b ≠ r.U z := by
  obtain ⟨a,e⟩ := r.side i.1
  have w : r.Inside x a := ⟨i.1,e⟩
  obtain ⟨b,o⟩ := r.extOpp i.1 (r.pOuter i.2) e
  have nb : b ≠ p := by
    intro t
    have bp : p ∈ r.C a := t ▸ o.1
    rcases fullAt i.2 j.2 (fun d => l (r.sameU d)) (r.v.s.2 _ _ (r.edge bp)) with h|h
    · exact i.1 (e.symm.trans h)
    exact l (w.eq.trans (r.sameU h))
  obtain ⟨c,k,m⟩ := r.outerPin o nb
  have u : r.Inside x c := ⟨i.1,k.trans e⟩
  exact ⟨c,b,u,m,fun d => no ⟨c,b,u.rev.1,r.regU j.1 d.symm,m.1,u.eq.symm,d⟩⟩

end Quartic.Six.Rows

