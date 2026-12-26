import Direct.EdgeGateBank
import Direct.CrownEnd

/-! A failed pin, a successful restriction and the uniform output bound. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fb I} {k n m r : ℕ}

/-- K can be increased by one on breaking a preliminary pin. -/
theorem from_weight {w : ℕ} (fits : 2^240 * w ≤ capital f) (bill : 2^k ≤ 2*w) :
    paidHere f (k+1) := by
  unfold paidHere
  calc
    2^(k+1+220) = (2:ℕ)^221 * 2^k := by rw [← pow_add, show k+1+220 = 221+k by omega]
    _ ≤ 2^221 * (2*w) := Nat.mul_le_mul_left _ bill
    _ ≤ 2^240 * w := by rw [← mul_assoc, ← pow_succ]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := fits

theorem capital_mono (h : V g ≤ V f) (u : ∀ b, U b g ≤ U b f) :
    capital g ≤ capital f :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (bank_compare h u) _) (Nat.pow_le_pow_left h _)

theorem fresh_pins {S : Finset I} {x : Input I}
    (copy : slice f S x = g) (fee : paidHere g n) : paidHere f n := by
  subst g
  exact le_trans fee (capital_mono (V_slice ..) (fun _ => U_slice ..))

theorem either_trial (left : paidHere f n) (right : paidHere f m) :
    paidHere f (max n m) := by
  rcases le_total n m with h|h
  · simpa [max_eq_right h] using right
  simpa [max_eq_left h] using left

/-- The final tree is charged by leaf occurrences on a uniform input. -/
theorem crop {t u : Fan.DT I} (pos : 1 ≤ n)
    (fresh : Fan.fresh t) (agree : t.run = u.run) (size : u.leaves ≤ 2^n)
    (cost : r ≤ 1 ∨ (0 < V t.run ∧ paidHere t.run r))
    (est : Predict (3*(512*n+m)) r t)
    {e : ℚ} (accuracy : (1/2:ℚ)^m ≤ e) :
    let d := 3*(512*n+m)
    (Fan.trim d t).leaves ≤ 2^d ∧
    Fan.loss (Fan.trim d t) u ≤ (Fintype.card (Input I) : ℚ) * e := by
  have count := comparator u agree.symm
  have le : r ≤ 512*n := by
    rcases cost with a|⟨p,b⟩
    · omega
    exact limit_price b p (by omega)
  obtain ⟨L,E⟩ := adaptive_trim (est.relax le) fresh accuracy
  exact ⟨L, by simpa only [Fan.loss,agree] using E⟩

end Direct.GraphGate
