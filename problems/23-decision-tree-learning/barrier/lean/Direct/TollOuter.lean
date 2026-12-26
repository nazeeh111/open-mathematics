import Direct.TollHistory
import Direct.CrownEnd

/-! Lift the normalized fee to physical predictions and the distribution on the input cube. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {k n m j r : ℕ}

theorem scale_up {k : ℕ} (p : 0 < k) {i j : ℕ} (h : i ≤ j) :
    scale k ^ i ≤ scale k ^ j :=
  Nat.pow_le_pow_right (scale_pos p) h

/-- At equal height only the selected child has full price.
All remaining visits are paid at most the preceding level. -/
theorem pay_level {c v w : ℕ} (p : 0 < k) (head : v ≤ scale k^(n+1)*c)
    (side : w ≤ scale k^n*j) :
    v+w ≤ scale k^(n+1) * (c+billed k j) := by
  have h : j ≤ scale k * billed k j := by
    have eq := Nat.div_add_mod (j+scale k-1) (scale k)
    have lt := Nat.mod_lt (j+scale k-1) (scale_pos p)
    unfold billed
    omega
  rw [Nat.mul_add]
  apply Nat.add_le_add head
  rw [pow_succ,Nat.mul_assoc]
  exact side.trans (Nat.mul_le_mul_left _ h)

theorem uniform {t u : Fan.DT I} (p : 0 < k) (pos : 0 < n)
    (fresh : Fan.fresh t) (agree : t.run = u.run) (size : u.leaves ≤ 2^n)
    (cost : good t.run r) (below : j ≤ m)
    {a : ℕ} (est : Predict (3*(scale k^m * (9*n)+a)) (scale k^j * r) t)
    {e : ℚ} (accuracy : (1/2:ℚ)^a ≤ e) :
    let d := 3*(scale k^m * (9*n)+a)
    (Fan.trim d t).leaves ≤ 2^d ∧
    Fan.loss (Fan.trim d t) u ≤ (Fintype.card (Input I) : ℚ) * e := by
  have count := comparator u agree.symm
  have le : r ≤ 9*n := by
    have v := budget_power cost n (by omega)
    omega
  have upper := Nat.mul_le_mul (scale_up p below) le
  obtain ⟨L,E⟩ := adaptive_trim (est.relax upper) fresh accuracy
  exact ⟨L, by simpa only [Fan.loss,agree] using E⟩

end Direct.Toll
