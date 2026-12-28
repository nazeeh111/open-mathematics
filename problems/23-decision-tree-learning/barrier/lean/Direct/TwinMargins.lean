import Direct.TwinCapacity

/-! Scale restrictions in the paired and ordinary experiments. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

/- The symbol M represents eta times the original logarithmic budget V. -/
variable {V d M H z w r q A B : ℝ}

/-- No threats from a single expensive position can be missed by the
preparatory small-scale test. -/
theorem early_two (small : 8*q ≤ d-r) (q1 : 1 ≤ q)
    (one : A ≤ V-d+r) (other : B ≤ 2*q) :
    A+B < V-q := by linarith

theorem band_empty (tiny : 1+d ≤ M/50000) (outside : A ≤ V-M)
    (budget : V-d ≤ H) (scale : 64*q ≤ M) (remaining : B ≤ 2*q) (pos : 0 ≤ q) :
    A+B < H-q := by linarith

theorem pair_expensive (tiny : 1+d ≤ M/50000) (outside : B ≤ V-M)
    (budget : V-d ≤ H) (scale : 64*q ≤ M) (pass : H-4*q ≤ A+B) (pos : 0 ≤ q) :
    d < A := by linarith

theorem short_extra (limited : A+B ≤ H) (threshold : H-4*q ≤ A) :
    B ≤ 4*q := by linarith

theorem fork_two (price : H-q ≤ A+B) (other : B ≤ 2*q)
    (scale : 4*q < H) : q < A := by linarith

theorem scope (loss : w ≤ d) (unit : 1 ≤ z)
    (tiny : 1+d ≤ M/50000) (upper : z ≤ 1+d) :
    1 ≤ 8*z ∧ 64*(8*z) ≤ M ∧ w ≤ M/50000 := by
  constructor
  · linarith
  constructor <;> linarith

end Direct.Twin
