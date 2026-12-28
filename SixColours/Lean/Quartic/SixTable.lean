import Quartic.SixContact
namespace Quartic.Six
open Finset B1 B1.Blocks
variable {V A : Type} [DecidableEq V] {g : V → V → Prop} {r : Blocks g}
  {k : V → Fin 3} {t : V → V → Fin 3} {w : A → V}
  {h : UnitId V → Fin 4} {m : UnitId V → Prop} {f : A → Fin 4}
  {x y z a b : V}

noncomputable def hi (p : Fin 4) : Fin 6 := ⟨p.val + 2, by omega⟩

theorem hiInj : Function.Injective hi :=
  fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg (fun a : Fin 6 => a.val) e))

noncomputable def paint (p : Fin 4) (w : Fin 6) (i j : Fin 3) : Fin 6 :=
  if symb i j = 0 then 0 else if symb i j = 1 then w else hi p

theorem paintCover (p : Fin 4) (w : Fin 6) {i j u v : Fin 3} (a : i ≠ j) (b : u ≠ v) :
    paint p w i u = paint p w j v ∨ paint p w i v = paint p w j u := by
  have ar : ∀ i j u v : Fin 3, i ≠ j → u ≠ v →
      symb i u = symb j v ∨ symb i v = symb j u := by decide
  unfold paint
  rcases ar i j u v a b with l|l
  · left; rw [l]
  right; rw [l]

theorem paintInj : ∀ (p : Fin 4) (w : Fin 6), w ≠ 0 → w ≠ hi p →
    ∀ i j u : Fin 3, paint p w i j = paint p w i u → j = u := by decide +kernel

theorem paintAway (p l : Fin 4) (w : Fin 6) (n : p ≠ l) (s : w ≠ hi l) (i j : Fin 3) :
    paint p w i j ≠ hi l := by
  unfold paint
  split
  · exact (by decide : ∀ t, 0 ≠ hi t) _
  split
  · exact s
  exact fun e => n (hiInj e)

theorem neutral (h : UnitId V → Fin 4) :
    ∃ q : UnitId V → UnitId V → Fin 4, (∀ X Y, q X Y = q Y X) ∧
      (∀ X Y, h X ≠ q X Y) ∧ (∀ X Y, q X Y ≠ 3) := by
  classical
  have ex (S : Finset (UnitId V)) : ∃ c : Fin 4, S.card ≤ 2 → c ≠ 3 ∧ ∀ X ∈ S, h X ≠ c := by
    by_cases a : S.card ≤ 2
    · have cap := (card_image_le (f := h) (s := S)).trans a
      obtain ⟨l,_,n⟩ := not_subset.mp (show ¬univ ⊆ insert 3 (S.image h) from by
        intro d
        have w := (card_le_card d).trans (card_insert_le _ _)
        rw [card_univ,Fintype.card_fin] at w; omega)
      simp only [mem_insert,not_or] at n
      exact ⟨l,fun _ => ⟨n.1,fun X i e => n.2 (mem_image.mpr ⟨X,i,e⟩)⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose q l using ex
  exact ⟨fun X Y => q {X,Y},fun X Y => congrArg q (pair_comm _ _),
    fun X Y => (l _ card_le_two).2 X (mem_insert_self _ _),fun X Y => (l _ card_le_two).1⟩

def Via (r : Blocks g) (x y : V) (U : UnitId V) : Prop :=
  ∃ a b, r.Outer x a ∧ r.Outer y b ∧ r.U a = U ∧ r.U b = U

theorem Via.rev {U : UnitId V} (e : Via r x y U) : Via r y x U := by
  obtain ⟨a,b,i,j,l,n⟩ := e; exact ⟨b,a,j,i,n,l⟩

theorem Via.uniq {U L : UnitId V} (i : Via r x y U) (j : Via r x y L) : U = L := by
  obtain ⟨a,_,p,_,l,_⟩ := i
  obtain ⟨b,_,q,_,n,_⟩ := j
  exact l.symm.trans ((congrArg r.U (r.outer_unique p q)).trans n)

structure Table (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (w : A → V) (h : UnitId V → Fin 4) (m : UnitId V → Prop) (f : A → Fin 4)
    (q : UnitId V → UnitId V → Fin 4) : Prop where
  lab : r.Labels k t
  ct : Contacts r w
  ps : Paint r.Adj (fun i => r.U (w i)) (Arrow r w) h m f
  symq : ∀ X Y, q X Y = q Y X
  neq : ∀ X Y, h X ≠ q X Y
  res : ∀ X Y, q X Y ≠ 3

namespace Table
variable {q : UnitId V → UnitId V → Fin 4}
  (s : Table r k t w h m f q) {U : UnitId V}

noncomputable def mid (r : Blocks g) (h : UnitId V → Fin 4)
    (q : UnitId V → UnitId V → Fin 4) (x y : V) : Fin 4 := by
  classical
  exact if e : ∃ U, Via r x y U then h (Classical.choose e) else q (r.U x) (r.U y)

theorem midVia (h : UnitId V → Fin 4) (q : UnitId V → UnitId V → Fin 4) (e : Via r x y U) :
    mid r h q x y = h U := by
  have m : ∃ U, Via r x y U := ⟨_,e⟩
  rw [mid,dif_pos m,(Classical.choose_spec m).uniq e]

noncomputable def alt (m : UnitId V → Prop) (U : UnitId V) : Fin 6 := by
  classical
  exact if m U then hi 3 else 1

noncomputable def tile (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (h : UnitId V → Fin 4) (m : UnitId V → Prop) (x y : V) :=
  paint (h (r.U x)) (alt m (r.U x)) (k x) (t x y)

noncomputable def col (r : Blocks g) (k : V → Fin 3) (t : V → V → Fin 3)
    (h : UnitId V → Fin 4) (m : UnitId V → Prop) (q : UnitId V → UnitId V → Fin 4)
    (x y : V) : Fin 6 := by
  classical
  exact if y ∈ r.C x then tile r k t h m x y else
    if x ∈ r.C y then tile r k t h m y x else hi (mid r h q x y)

theorem onCol (k t h m q) (i : y ∈ r.C x) :
    col r k t h m q x y = paint (h (r.U x)) (alt m (r.U x)) (k x) (t x y) := by
  classical
  simp only [col,if_pos i,tile]

theorem gap (k t h m q) (i : r.Blank x y) : col r k t h m q x y = hi (mid r h q x y) := by
  classical
  simp only [col,if_neg i.1,if_neg i.2]

omit [DecidableEq V] in
theorem altDiff {l : Fin 4} (e : m U → l ≠ 3) : alt m U ≠ hi l := by
  classical
  unfold alt
  split
  · exact fun p => e (by assumption) (hiInj p.symm)
  exact (by decide : ∀ t, 1 ≠ hi t) _

include s

theorem midSym (x y : V) : mid r h q x y = mid r h q y x := by
  classical
  by_cases p : ∃ U, Via r x y U
  · obtain ⟨_,e⟩ := p; rw [midVia h q e,midVia h q e.rev]
  have n : ¬∃ U, Via r y x U := fun ⟨u,e⟩ => p ⟨u,e.rev⟩
  rw [mid,mid,dif_neg p,dif_neg n,s.symq]

theorem sym (x y : V) : col r k t h m q x y = col r k t h m q y x := by
  classical
  by_cases i : y ∈ r.C x
  · by_cases j : x ∈ r.C y
    · rw [onCol k t h m q i,onCol k t h m q j]
      by_cases e : r.C y = r.D x
      · rw [s.lab.own e,s.lab.own (r.opposite e).2.2.symm,r.oppU e]
        unfold paint symb
        rw [Nat.add_comm]
      have a : r.Outer x y := ⟨i,e⟩
      have b : r.Outer y x := ⟨j,fun l => e (r.opposite l).2.2.symm⟩
      rw [s.lab.pin (r.receives b),s.lab.pin (r.receives a),s.lab.over a,s.lab.over b]
      rfl
    simp only [col,if_pos i,if_neg j]
  by_cases j : x ∈ r.C y
  · simp only [col,if_neg i,if_pos j]
  simp only [col,if_neg i,if_neg j,s.midSym x y]

theorem spare (e : y ∉ r.C x) : ∃ l, h (r.U x) ≠ l ∧ alt m (r.U x) ≠ hi l ∧
    col r k t h m q x y = hi l := by
  classical
  have adj {a b} (i : r.Outer x a) (w : r.U a = r.U b) : h (r.U x) ≠ h (r.U b) :=
    w ▸ s.ps.dif (r.local_edge i)
  by_cases j : x ∈ r.C y
  · have o := r.asymm j e
    refine ⟨_,(s.ps.dif (r.local_edge o)).symm,altDiff (fun n => s.ps.pin n (r.U y)),?_⟩
    rw [s.sym,onCol k t h m q j,s.lab.tip o e,s.lab.over o]
    rfl
  rw [gap k t h m q (show r.Blank x y from ⟨e,j⟩)]
  by_cases b : ∃ U, Via r x y U
  · obtain ⟨U,l⟩ := b
    rw [midVia h q l]
    obtain ⟨a,_,i,_,rfl,_⟩ := l
    exact ⟨_,adj i rfl,altDiff (fun n => s.ps.pin n _),rfl⟩
  rw [mid,dif_neg b]
  exact ⟨_,s.neq _ _,altDiff (fun _ => s.res _ _),rfl⟩

theorem proper : Proper g (col r k t h m q) := by
  refine ⟨fun {_ _} _ => s.sym _ _,?_⟩
  have dis {x y z} (i : y ∈ r.C x) (e : z ∉ r.C x)
      (l : col r k t h m q x y = col r k t h m q x z) : False := by
    obtain ⟨_,a,b,t0⟩ := s.spare e
    rw [onCol k t h m q i,t0] at l
    exact paintAway _ _ _ a b _ _ l
  intro x y z a b e
  by_cases i : y ∈ r.C x
  · by_cases j : z ∈ r.C x
    · rw [onCol k t h m q i,onCol k t h m q j] at e
      have n : alt m (r.U x) ≠ 0 := by unfold alt; split <;> decide
      exact s.lab.col i j (paintInj _ _ n (altDiff (fun l => s.ps.pin l _)) _ _ _ e)
    exact (dis i j e).elim
  by_cases j : z ∈ r.C x
  · exact (dis j i e.symm).elim
  exact r.spare a i b j

end Table
end Quartic.Six

