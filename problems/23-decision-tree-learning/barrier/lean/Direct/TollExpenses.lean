import Direct.TollRoom
import Direct.TollReaches
import Direct.TollPlay

/-! Both phases fit the parent allowance, including a failed pin and survivor-specific continuation. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f G R : Fb I} {Z : Finset J} {p : J} {a : J → ℕ}
    {k u c n m t b : ℕ}

theorem Ceiling.rate (bound : Ceiling f c) : V f^9 ≤ 2^(c+7) :=
  (minimum_bank f).trans bound.next.le

theorem Ceiling.combine (bound : Ceiling f c) (pos : 0 < k)
    (shortfall : u < c) (pin : t ≤ 1)
    (first : n ≤ 2*k*(room k c u+1))
    (suffix : m ≤ 2*k*(room k c u+1)) :
    paid f (u+billed k (t+n+m)) := by
  have r := room_bill pos shortfall first suffix
  have est := scaled pos (show t+n+m ≤ scale k * (c-u) by omega)
  apply bound.fits.weaker
  unfold billed
  omega

theorem Ceiling.finish (bound : Ceiling f c) (pk : 0 < k)
    (path : Reaches q k p ∅ Z a n) (off : p ∉ Z)
    (initial : total q ∅ a ≤ (2*k*V f)^9) (hold : a p = u - 1)
    (suffix : b * 2^(u-1) ≤ (2*k*V f)^9) (steps : m ≤ limit k b)
    (price : u < c) (pin : t ≤ 1) :
    paid f (u+billed k (t+n+m)) := by
  obtain ⟨w,lo,run⟩ := path.balance off
  rw [hold] at lo
  have r := run.bound (by omega : 0 < 2*k) lo (top_price bound.rate _ initial u)
  have z := residual_price bound.rate suffix
  exact bound.combine pk price pin (r.trans (Nat.mul_le_mul_left _ (by omega)))
    (steps.trans (Nat.mul_le_mul_left _ (by omega)))

theorem Ceiling.no_mark (bound : Ceiling f c) (pk : 0 < k) (big : 2 ≤ V f)
    (path : Play q k ∅ Z a n)
    (initial : total q ∅ a ≤ (2*k*V f)^9)
    (suffix : b ≤ (2*k*V f)^9) (steps : m ≤ limit k b) (pin : t ≤ 1) :
    paid f (billed k (t+n+m)) := by
  have z := residual_price (u := 0) bound.rate (by simpa using suffix : b*2^(0-1) ≤ _)
  have w := residual_price (u := 0) bound.rate
    (by simpa using initial : total q ∅ a * 2^(0-1) ≤ _)
  have r := path.cost pk
  have cpos := bound.small big
  have eq := bound.combine pk (show 0 < c by omega) pin
    (r.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ w)))
    (steps.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ z)))
  simpa using eq

end Direct.Toll
