import Direct.CrownCherries

/-! Stochastic shares and deterministic choices at a live cofactor. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I} {i : I}

/-- The split probabilities need only the V recurrence on the block
itself. They are rational with common denominator the indicated sum. -/
def denom (f : Fb I) (i : I) := V (atBit f i false) + V (atBit f i true)

theorem denominator (step : 0 < denom f i) : V f ≤ denom f i := by
  have h := V_step f i
  change V f ≤ max 1 (denom f i) at h
  omega

theorem last_literal (no : denom f i = 0) (p : live f) :
    V f = 1 := by
  have h := V_step f i
  have a := V_positive p
  change V f ≤ max 1 (denom f i) at h
  omega

theorem branch_share (step : 0 < denom f i) (b : Bool) :
    V (atBit f i b)*V f ≤ denom f i * V (atBit f i b) :=
  (Nat.mul_le_mul_left _ (denominator step)).trans_eq (mul_comm ..)

/-- A branch with a live block and a good ratio always exists, even
if one cofactor is constant. -/
theorem choose_branch {c : Bool → ℕ} {v : ℕ} (step : 0 < denom f i)
    (sum : c false+c true ≤ v) :
    ∃ b : Bool, 0 < V (atBit f i b) ∧
      V (atBit f i b) ≤ V f ∧ c b*V f ≤ v*V (atBit f i b) := by
  by_contra fail
  have h : ∀ b : Bool, 0 < V (atBit f i b) →
        v*V (atBit f i b) < c b*V f := by
    intro b p
    exact lt_of_not_ge (fun e => fail ⟨b,p,V_pin f i b,e⟩)
  have l : (c false+c true)*V f ≤ v*denom f i :=
    Nat.mul_le_mul sum (denominator step)
  unfold denom at step l
  rw [add_mul,mul_add] at l
  by_cases a : V (atBit f i false) = 0
  · have := h true (by omega)
    rw [a,mul_zero] at l
    omega
  have u := h false (by omega)
  by_cases b : V (atBit f i true) = 0
  · rw [b,mul_zero] at l
    omega
  have := h true (by omega)
  omega

end Direct.GraphGate
