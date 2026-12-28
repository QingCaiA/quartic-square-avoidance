import Quartic.SixLocal
namespace Quartic.Six.OnRing
open Finset Neon Triple
abbrev V := Fin 13

noncomputable def line (x : V) : ℕ :=
  if x.val = 0 then 274878006336 else
  if x.val = 1 then 68719478912 else
  if x.val = 2 then 180241 else
  if x.val = 3 then 51539611682 else
  if x.val = 4 then 12059392 else
  if x.val = 5 then 13631811 else
  if x.val = 6 then 22548733952 else
  if x.val = 7 then 4295184384 else
  if x.val = 8 then 181462368256 else
  if x.val = 9 then 354334801920 else
  if x.val = 10 then 294912000 else
  if x.val = 11 then 218631168 else
  704643084
noncomputable def digit (x y : V) : ℕ := line x / 8 ^ y.val % 8
def G (x y : V) : Prop := 0 < digit x y
noncomputable instance decG (x y : V) : Decidable (G x y) := by unfold G; infer_instance

def listed (x y : V) :=
  (x = 0 ∧ y = 2) ∨
  (x = 0 ∧ y = 3) ∨
  (x = 0 ∧ y = 5) ∨
  (x = 0 ∧ y = 12) ∨
  (x = 1 ∧ y = 2) ∨
  (x = 1 ∧ y = 3) ∨
  (x = 1 ∧ y = 12) ∨
  (x = 2 ∧ y = 4) ∨
  (x = 2 ∧ y = 5) ∨
  (x = 3 ∧ y = 4) ∨
  (x = 3 ∧ y = 11) ∨
  (x = 4 ∧ y = 6) ∨
  (x = 4 ∧ y = 7) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 5 ∧ y = 7) ∨
  (x = 6 ∧ y = 10) ∨
  (x = 6 ∧ y = 11) ∨
  (x = 7 ∧ y = 10) ∨
  (x = 8 ∧ y = 10) ∨
  (x = 8 ∧ y = 11) ∨
  (x = 8 ∧ y = 12) ∨
  (x = 9 ∧ y = 10) ∨
  (x = 9 ∧ y = 11) ∨
  (x = 9 ∧ y = 12)

set_option synthInstance.maxSize 512 in
theorem edges : ∀ x y, G x y ↔ listed x y ∨ listed y x := by unfold listed; decide +kernel

theorem simple : Simple G := by unfold Simple; decide +kernel

theorem degree : Degree G 4 := by
  have bound : ∀ x, (univ.filter (G x)).card ≤ 4 := by decide +kernel
  refine ⟨?_,12,univ.filter (G 12),fun _ i => (mem_filter.mp i).2,by decide +kernel⟩
  intro x S h
  exact (card_le_card (show S ⊆ univ.filter (G x) from
    fun y i => mem_filter.mpr ⟨mem_univ _,h y i⟩)).trans (bound x)

theorem poor : ∀ x, Poor G x ↔ x = 12 := by
  simp only [Poor,byCount]
  decide +kernel

theorem through : ∃ x y z, Quad G 12 x y z :=
  ⟨0,2,1,by constructor <;> decide +kernel⟩

noncomputable def ink (x y : V) : Fin 6 := ⟨(digit x y - 1) % 6,Nat.mod_lt _ (by decide)⟩

theorem six : Free G 6 := by
  refine ⟨ink,?_,?_⟩
  · constructor <;> decide +kernel
  have all : ∀ x y, G x y → ∀ z, G y z → x ≠ z → ∀ w, G z w → G w x → y ≠ w →
      ink x y = ink z w ∨ ink y z = ink w x := by decide +kernel
  exact fun x y z w i j k l n m => all x y i z j n w k l m

variable {C : Type} {c : V → V → C}

theorem divide (h : Proper G c) (t : Safe G c)
    {x y a b d : V} (xy : x ≠ y) (i : Common G x y a) (j : Common G x y b)
    (k : Common G x y d) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    c x a = c y b ∨ c x a = c y d := by
  have pair {w} (l : Common G x y w) (ne : a ≠ w) :
      c x a = c y w ∨ c y a = c x w := by
    have q := i.square l simple xy ne
    exact (t q.a q.b q.c q.d q.e q.f).imp_right
      (fun e => (h.sym q.b).symm.trans (e.trans (h.sym q.d)))
  rcases pair j ab with l|l
  · exact .inl l
  exact .inr ((pair k ad).resolve_right (fun m => bd (h.inj j.1 k.1 (l.symm.trans m))))

theorem far (h : Proper G c) (t : Safe G c) {i j : V} (u : i = 2 ∨ i = 3) (v : j = 10 ∨ j = 11) :
    c i 4 ≠ c j 6 := by
  have a : c i 4 = c 12 0 ∨ c i 4 = c 12 1 := by
    rcases u with rfl|rfl
    · exact Rows.transport (x := 0) (a := 1) (u := 2) (v := 3) (p := 12) (w := 4)
        simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    exact Rows.transport (x := 0) (a := 1) (u := 3) (v := 2) (p := 12) (w := 4)
      simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
      (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
  have b : c j 6 = c 12 8 ∨ c j 6 = c 12 9 := by
    rcases v with rfl|rfl
    · exact Rows.transport (x := 8) (a := 9) (u := 10) (v := 11) (p := 12) (w := 6)
        simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    exact Rows.transport (x := 8) (a := 9) (u := 11) (v := 10) (p := 12) (w := 6)
      simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
      (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
  intro e
  rw [e] at a
  have l {x y : V} (m : c j 6 = c 12 x) (n : c j 6 = c 12 y) (u : G 12 x) (v : G 12 y)
      (d : x ≠ y) : False := d (h.inj u v (m.symm.trans n))
  rcases a with a|a <;> rcases b with b|b <;> exact l a b (by decide +kernel) (by decide +kernel) (by decide)

theorem bridge (h : Proper G c) (t : Safe G c) : c 4 6 = c 3 11 ∧ c 6 10 = c 2 5 := by
  have i := t (show G 3 4 by decide +kernel) (show G 4 6 by decide +kernel)
    (show G 6 11 by decide +kernel) (show G 11 3 by decide +kernel) (by decide) (by decide)
  rw [h.sym (show G 6 11 by decide +kernel),h.sym (show G 11 3 by decide +kernel)] at i
  have j := Rows.transport (x := 4) (a := 5) (u := 6) (v := 7) (p := 2) (w := 10)
    simple h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
  exact ⟨i.resolve_left (far h t (.inr rfl) (.inr rfl)),
    j.resolve_left (fun e => far h t (.inl rfl) (.inl rfl) (e.symm.trans (h.sym (show G 6 10 by decide +kernel))))⟩


theorem row (h : Proper G c) (t : Safe G c) (i : V) (e : G 0 i) (d : i ≠ 5) :
    ∃ a : V, (a = 2 ∨ a = 3) ∧ ∃ b : V, (b = 0 ∨ b = 1 ∨ b = 4) ∧ c 0 i = c a b := by
  have which : ∀ i, G 0 i → i ≠ 5 → i = 2 ∨ i = 3 ∨ i = 12 := by decide +kernel
  rcases which i e d with rfl|rfl|rfl
  · exact ⟨2,.inl rfl,0,.inl rfl,h.sym e⟩
  · exact ⟨3,.inr rfl,0,.inl rfl,h.sym e⟩
  have m := divide (x := 0) (y := 1) (a := 12) (b := 2) (d := 3) h t (by decide)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
  rcases m with k|k
  · exact ⟨2,.inl rfl,1,by decide,k.trans (h.sym (by decide +kernel))⟩
  exact ⟨3,.inr rfl,1,by decide,k.trans (h.sym (by decide +kernel))⟩

theorem excludes (h : Proper G c) (t : Safe G c) (i : V) (e : G 0 i) :
    c 0 i ≠ c 6 10 ∧ c 0 i ≠ c 4 6 := by
  obtain ⟨v,u⟩ := bridge h t
  by_cases d : i = 5
  · subst i
    have q := divide (x := 4) (y := 5) (a := 6) (b := 2) (d := 7) h t (by decide)
      (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
      (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
    rw [h.sym e,u,h.sym (show G 2 5 by decide +kernel)]
    have away (x : V) (g : G 5 x) (n : (0 : V) ≠ x) : c 5 0 ≠ c 5 x :=
      fun m => n (h.inj (simple.2 _ _ e) g m)
    refine ⟨away _ (by decide +kernel) (by decide),?_⟩
    rcases q with k|k <;> rw [k] <;> exact away _ (by decide +kernel) (by decide)
  obtain ⟨a,l,b,m,w⟩ := row h t i e d
  have at2 : ∃ j : V, (j = 0 ∨ j = 1 ∨ j = 4) ∧ c 0 i = c 2 j := by
    rcases l with rfl|rfl
    · exact ⟨_,m,w⟩
    rcases m with rfl|rfl|rfl
    · have j := divide (x := 3) (y := 2) (a := 0) (b := 1) (d := 4) h t (by decide)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
      rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
    · have j := divide (x := 3) (y := 2) (a := 1) (b := 0) (d := 4) h t (by decide)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
      rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
    · have j := divide (x := 3) (y := 2) (a := 4) (b := 0) (d := 1) h t (by decide)
        (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
      rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
  have at3 : ∃ j : V, (j = 0 ∨ j = 1 ∨ j = 4) ∧ c 0 i = c 3 j := by
    rcases l with rfl|rfl
    · rcases m with rfl|rfl|rfl
      · have j := divide (x := 2) (y := 3) (a := 0) (b := 1) (d := 4) h t (by decide)
          (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
          (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
        rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
      · have j := divide (x := 2) (y := 3) (a := 1) (b := 0) (d := 4) h t (by decide)
          (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
          (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
        rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
      · have j := divide (x := 2) (y := 3) (a := 4) (b := 0) (d := 1) h t (by decide)
          (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
          (by constructor <;> decide +kernel) (by decide) (by decide) (by decide)
        rcases j with k|k <;> (refine ⟨_,?_,w.trans k⟩; decide)
    exact ⟨_,m,w⟩
  obtain ⟨j,l1,e1⟩ := at2
  obtain ⟨k,l2,e2⟩ := at3
  rw [u,v]
  constructor
  · rw [e1]
    rcases l1 with rfl|rfl|rfl <;> (intro l; have := h.inj (by decide +kernel) (by decide +kernel) l; contradiction)
  rw [e2]
  rcases l2 with rfl|rfl|rfl <;> (intro l; have := h.inj (by decide +kernel) (by decide +kernel) l; contradiction)

theorem noFive : ¬Free G 5 := by
  rintro ⟨c,h,t⟩
  let S := univ.filter (G 0)
  let B := S.image (c 0)
  have size : B.card = 4 := by
    have inj : Set.InjOn (c 0) ↑S := fun _ i _ j m => h.inj (mem_filter.mp i).2 (mem_filter.mp j).2 m
    rw [show B = S.image (c 0) from rfl,card_image_iff.mpr inj]
    unfold S; decide +kernel
  have v : c 4 6 ∉ B := by
    intro m; obtain ⟨i,j,l⟩ := mem_image.mp m; exact (excludes h t i (mem_filter.mp j).2).2 l
  have u : c 6 10 ∉ B := by
    intro m; obtain ⟨i,j,l⟩ := mem_image.mp m; exact (excludes h t i (mem_filter.mp j).2).1 l
  have d : c 4 6 ≠ c 6 10 := by
    rw [h.sym (show G 4 6 by decide +kernel)]
    exact fun l => (by decide : (4 : V) ≠ 10) (h.inj (by decide +kernel) (by decide +kernel) l)
  have hi := card_le_univ (insert (c 4 6) (insert (c 6 10) B))
  rw [card_insert_of_not_mem (by simp [d,v]),card_insert_of_not_mem u,size,Fintype.card_fin] at hi
  omega

theorem result : Fintype.card V = 13 ∧ Simple G ∧ Degree G 4 ∧
    (∀ x, Poor G x ↔ x = 12) ∧ (∃ a z b, Quad G 12 a z b) ∧ Avoidable G ∧ ExactSix G :=
  ⟨Fintype.card_fin _,simple,degree,poor,through,six.possible,threshold six noFive⟩

end Quartic.Six.OnRing

