import Quartic.SixMinimal
import Quartic.SixOnRing

namespace Quartic.Six
open Neon

theorem optimumThrough (q : ℕ) :
    (∀ (V : Type) [Fintype V] (g : V → V → Prop) (p : V), Bend.Host g →
      Avoidable g → (∀ x, Poor g x ↔ x = p) → (∃ a z b, Quad g p a z b) → Free g q) ↔ 6 ≤ q := by
  constructor
  · intro a
    exact (threshold OnRing.six OnRing.noFive q).mp (a _ _ _ ⟨OnRing.simple,OnRing.degree.1⟩
      OnRing.six.possible OnRing.poor OnRing.through)
  exact fun n _ _ _ _ h a one sq => enlarge n (through h a one sq)

theorem optimumLocal (k : ℕ) :
    (∀ (V : Type) [Fintype V] (g : V → V → Prop) (p : V), Bend.Host g →
      (∀ x, Poor g x ↔ x = p) → (∃ a z b, Quad g p a z b) → (Local g k ↔ Avoidable g))
      ↔ 9 ≤ k := by
  constructor
  · intro a
    by_contra n
    have m : Local PinNine.G k := fun S i => PinNine.eight S (by omega)
    exact PinNine.impossible ((a _ _ _ ⟨PinNine.simple,PinNine.degree.1⟩
      PinNine.poor PinNine.through).mp m)
  intro n V _ g p h one _
  exact ⟨fun m => ((nine h.s h.d one).mp (fun S k => m S (k.trans n))).possible,
    fun m => restrict m k⟩

end Quartic.Six

