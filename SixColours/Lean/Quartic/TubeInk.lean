import Quartic.Tube

namespace Quartic
namespace Tube
variable {n : ℕ} {x y z t : Point n}

noncomputable def ink (x y : Point n) : Fin 5 :=
  if x.1 = y.1 then ⟨(x.2.val+y.2.val)%3,by omega⟩
  else ⟨3+(min x.1.val y.1.val)%2,by omega⟩

theorem proper : Proper (Adj (n := n)) ink := by
  constructor
  · intro x y _
    unfold ink
    split <;> split <;> apply Fin.ext <;> simp only <;> omega
  intro x y z a b e
  have w := congrArg Fin.val e
  unfold ink at w
  split at w <;> split at w <;> simp only at w
  all_goals
    unfold Adj at a b
    apply Prod.ext <;> omega

theorem apart (a : x ≠ y) : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
  by_cases e : x.1 = y.1
  · exact .inr fun k => a (Prod.ext e k)
  exact .inl e

theorem horizontal (a : Quad Adj x y z t) (ne : x.1 ≠ y.1) : ink x y = ink z t := by
  have h := apart a.e
  have k := apart a.f
  obtain ⟨i,j⟩ := a.a.resolve_left (fun e => ne e.1)
  have l := a.b
  have m := a.c
  have r := a.d
  unfold Adj at l m r
  have u : z.1 = y.1 ∧ t.1 = x.1 := by
    rcases l with l|l <;> rcases m with m|m <;> rcases r with r|r <;> omega
  unfold ink
  rw [if_neg ne,if_neg (show z.1 ≠ t.1 by omega)]
  apply Fin.ext
  simp only
  omega

theorem safe : Safe (Adj (n := n)) ink := by
  intro x y z t a b c d h k
  have sq : Quad Adj x y z t := ⟨a,b,c,d,h,k⟩
  by_cases i : x.1 = y.1
  · by_cases j : y.1 = z.1
    · by_cases o : z.1 = t.1
      · have f := apart h
        have l := apart k
        unfold Adj at a b c d
        exfalso
        omega
      exact .inl (horizontal sq.rot.rot o).symm
    exact .inr (horizontal sq.rot j)
  exact .inl (horizontal sq i)

theorem five : Free (Adj (n := n)) 5 := ⟨ink,proper,safe⟩
end Tube
end Quartic

