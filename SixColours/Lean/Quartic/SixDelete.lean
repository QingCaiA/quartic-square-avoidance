import Quartic.SixPinNine
namespace Quartic.Six.PinNine
open Finset Neon Triple

noncomputable instance decCut (z x y : V) : Decidable (cut G z x y) := by unfold cut; infer_instance

noncomputable def vr (k a : V) : ℕ :=
  if k.val = 0 then if a.val = 0 then 0 else if a.val = 1 then 67109504 else if a.val = 2 then 6553616 else if a.val = 3 then 524296 else if a.val = 4 then 25952256 else if a.val = 5 then 53477376 else if a.val = 6 then 144448 else if a.val = 7 then 49344 else 102432 else
  if k.val = 1 then if a.val = 0 then 67109504 else if a.val = 1 then 0 else if a.val = 2 then 6553602 else if a.val = 3 then 524289 else if a.val = 4 then 25952256 else if a.val = 5 then 53477376 else if a.val = 6 then 144448 else if a.val = 7 then 49344 else 102404 else
  if k.val = 2 then if a.val = 0 then 16778240 else if a.val = 1 then 33554944 else if a.val = 2 then 0 else if a.val = 3 then 786442 else if a.val = 4 then 53477376 else if a.val = 5 then 73662464 else if a.val = 6 then 50688 else if a.val = 7 then 102400 else 143377 else
  if k.val = 3 then if a.val = 0 then 33554496 else if a.val = 1 then 16777344 else if a.val = 2 then 9175057 else if a.val = 3 then 0 else if a.val = 4 then 53477376 else if a.val = 5 then 73662464 else if a.val = 6 then 49344 else if a.val = 7 then 102656 else 143370 else
  if k.val = 4 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 0 else if a.val = 5 then 73924608 else if a.val = 6 then 66240 else if a.val = 7 then 98560 else 131083 else
  if k.val = 5 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 73924608 else if a.val = 5 then 0 else if a.val = 6 then 8896 else if a.val = 7 then 12544 else 16395 else
  if k.val = 6 then if a.val = 0 then 16778880 else if a.val = 1 then 33555136 else if a.val = 2 then 2097178 else if a.val = 3 then 11 else if a.val = 4 then 54525952 else if a.val = 5 then 73400320 else if a.val = 6 then 0 else if a.val = 7 then 106560 else 143377 else
  if k.val = 7 then if a.val = 0 then 16778880 else if a.val = 1 then 33555136 else if a.val = 2 then 262170 else if a.val = 3 then 524299 else if a.val = 4 then 67895296 else if a.val = 5 then 51380224 else if a.val = 6 then 144448 else if a.val = 7 then 0 else 114705 else
   if a.val = 0 then 1088 else if a.val = 1 then 1664 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 6815744 else if a.val = 5 then 5242880 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 0

noncomputable def vc (k a b : V) : Fin 4 :=
  ⟨(vr k a / 8 ^ b.val % 8 - 1) % 4,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
theorem deletePoint : ∀ k : V, Free (cut G k) 4 := by
  have sym : ∀ (k : V) x y, cut G k x y → vc k x y = vc k y x := by decide +kernel
  have inj : ∀ (k : V) x y, cut G k x y → ∀ z, cut G k x z → vc k x y = vc k x z → y = z := by decide +kernel
  have safe : ∀ (k : V) x y, cut G k x y → ∀ z, cut G k y z → x ≠ z →
      ∀ w, cut G k z w → cut G k w x → y ≠ w →
      vc k x y = vc k z w ∨ vc k y z = vc k w x := by decide +kernel
  exact fun k => ⟨vc k,⟨fun {_ _} => sym k _ _,fun {_ _ _} i => inj k _ _ i _⟩,
    fun x y z w i j l m a b => safe k x y i z j a w l m b⟩

theorem eight : Local G 8 := by
  intro S i
  obtain ⟨z,_,d⟩ := not_subset.mp (show ¬univ ⊆ S from by
    intro n
    have := card_le_card n
    rw [card_univ,Fintype.card_fin] at this
    omega)
  apply Free.possible (q := 4)
  apply shrink _ (deletePoint z)
  exact fun {_ _} m => ⟨fun e => d (e ▸ m.1),fun e => d (e ▸ m.2.1),m.2.2⟩

theorem result : Fintype.card V = 9 ∧ Simple G ∧ Degree G 4 ∧
    (∀ x, Poor G x ↔ x = 8) ∧ (∃ a z b, Quad G 8 a z b) ∧ Local G 8 ∧ ¬Avoidable G :=
  ⟨Fintype.card_fin _,simple,degree,poor,through,eight,impossible⟩
end Quartic.Six.PinNine

