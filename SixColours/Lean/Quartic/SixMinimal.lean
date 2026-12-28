import Quartic.SixDelete
namespace Quartic.Six.PinNine

abbrev K := Fin 15
noncomputable def atEdge (k : K) : V × V :=
  if k.val = 0 then (0,2) else
  if k.val = 1 then (0,3) else
  if k.val = 2 then (0,8) else
  if k.val = 3 then (1,2) else
  if k.val = 4 then (1,3) else
  if k.val = 5 then (1,8) else
  if k.val = 6 then (2,6) else
  if k.val = 7 then (2,7) else
  if k.val = 8 then (3,6) else
  if k.val = 9 then (4,6) else
  if k.val = 10 then (4,7) else
  if k.val = 11 then (4,8) else
  if k.val = 12 then (5,6) else
  if k.val = 13 then (5,7) else
  (5,8)
def remove (k : K) (x y : V) := G x y ∧ atEdge k ≠ (x,y) ∧ atEdge k ≠ (y,x)
noncomputable instance decRem (k : K) (x y : V) : Decidable (remove k x y) := by
  unfold remove; infer_instance
noncomputable def er (k : K) (a : V) : ℕ :=
  if k.val = 0 then if a.val = 0 then 50332160 else if a.val = 1 then 83887744 else if a.val = 2 then 8650768 else if a.val = 3 then 524313 else if a.val = 4 then 69992448 else if a.val = 5 then 24117248 else if a.val = 6 then 144448 else if a.val = 7 then 102656 else 49195 else
  if k.val = 1 then if a.val = 0 then 33554496 else if a.val = 1 then 83886720 else if a.val = 2 then 9175057 else if a.val = 3 then 524296 else if a.val = 4 then 73662464 else if a.val = 5 then 53477376 else if a.val = 6 then 136384 else if a.val = 7 then 45312 else 114730 else
  if k.val = 2 then if a.val = 0 then 1088 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 73924608 else if a.val = 5 then 55574528 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 114696 else
  if k.val = 3 then if a.val = 0 then 67109504 else if a.val = 1 then 33556480 else if a.val = 2 then 6553602 else if a.val = 3 then 524321 else if a.val = 4 then 25952256 else if a.val = 5 then 53477376 else if a.val = 6 then 144448 else if a.val = 7 then 49344 else 102420 else
  if k.val = 4 then if a.val = 0 then 83887168 else if a.val = 1 then 16777344 else if a.val = 2 then 9175057 else if a.val = 3 then 262146 else if a.val = 4 then 73924608 else if a.val = 5 then 55574528 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 114701 else
  if k.val = 5 then if a.val = 0 then 83887168 else if a.val = 1 then 1664 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 73924608 else if a.val = 5 then 55574528 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 114693 else
  if k.val = 6 then if a.val = 0 then 16778880 else if a.val = 1 then 33555136 else if a.val = 2 then 2097178 else if a.val = 3 then 524299 else if a.val = 4 then 61865984 else if a.val = 5 then 74711040 else if a.val = 6 then 181248 else if a.val = 7 then 118848 else 143377 else
  if k.val = 7 then if a.val = 0 then 16778880 else if a.val = 1 then 33555136 else if a.val = 2 then 262170 else if a.val = 3 then 524299 else if a.val = 4 then 78381056 else if a.val = 5 then 91226112 else if a.val = 6 then 144448 else if a.val = 7 then 118784 else 180241 else
  if k.val = 8 then if a.val = 0 then 83887168 else if a.val = 1 then 16779904 else if a.val = 2 then 9175057 else if a.val = 3 then 42 else if a.val = 4 then 53477376 else if a.val = 5 then 73662464 else if a.val = 6 then 49344 else if a.val = 7 then 102656 else 143373 else
  if k.val = 9 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 44040192 else if a.val = 5 then 90701824 else if a.val = 6 then 66240 else if a.val = 7 then 119040 else 172043 else
  if k.val = 10 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 67633152 else if a.val = 5 then 36700160 else if a.val = 6 then 139968 else if a.val = 7 then 33024 else 81931 else
  if k.val = 11 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 6815744 else if a.val = 5 then 89128960 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 163851 else
  if k.val = 12 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 90701824 else if a.val = 5 then 44040192 else if a.val = 6 then 8896 else if a.val = 7 then 176384 else 86027 else
  if k.val = 13 then if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 73924608 else if a.val = 5 then 34603008 else if a.val = 6 then 139968 else if a.val = 7 then 12544 else 81931 else
   if a.val = 0 then 50332736 else if a.val = 1 then 16778880 else if a.val = 2 then 9175057 else if a.val = 3 then 262170 else if a.val = 4 then 73924608 else if a.val = 5 then 5242880 else if a.val = 6 then 139968 else if a.val = 7 then 78080 else 16395

noncomputable def ec (k : K) (a b : V) : Fin 5 :=
  ⟨(er k a / 8 ^ b.val % 8 - 1) % 5,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 6000000 in
theorem deleteEdge : ∀ k : K, Free (remove k) 5 := by
  have sym : ∀ (k : K) x y, remove k x y → ec k x y = ec k y x := by decide +kernel
  have inj : ∀ (k : K) x y, remove k x y → ∀ z, remove k x z → ec k x y = ec k x z → y = z := by decide +kernel
  have safe : ∀ (k : K) x y, remove k x y → ∀ z, remove k y z → x ≠ z →
      ∀ w, remove k z w → remove k w x → y ≠ w →
      ec k x y = ec k z w ∨ ec k y z = ec k w x := by decide +kernel
  exact fun k => ⟨ec k,⟨fun {_ _} => sym k _ _,fun {_ _ _} i => inj k _ _ i _⟩,
    fun x y z w i j l m a b => safe k x y i z j a w l m b⟩

theorem minimal (u : V → V → Prop) (s : Simple u) (sub : ∀ ⦃x y⦄, u x y → G x y)
    (strict : ∃ x y, G x y ∧ ¬u x y) : Free u 5 := by
  have all : ∀ x y, G x y → ∃ k : K, atEdge k = (x,y) ∨ atEdge k = (y,x) := by decide +kernel
  obtain ⟨x,y,i,d⟩ := strict
  obtain ⟨k,l⟩ := all _ _ i
  apply shrink _ (deleteEdge k)
  intro a b t
  have test {a b} (m : u a b) (j : atEdge k = (a,b)) : False := by
    rw [j] at l
    rcases l with w|w
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj w; exact d m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w; exact d (s.2 _ _ m)
  exact ⟨sub t,test t,test (s.2 _ _ t)⟩

end Quartic.Six.PinNine

