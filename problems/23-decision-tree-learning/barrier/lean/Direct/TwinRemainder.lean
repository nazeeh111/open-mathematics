import Direct.TwinMargins

/-! The two different margins after the last failing paired experiment. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

variable {V d M H z w r q x p P b : ℝ}

theorem on_band (cut : z = 1+d-w) (partner : P ≤ w+r)
    (band : r ≤ V-d+b) : z ≤ 1+b+V-P := by linarith

/-- The price of *unread* reserved positions can be recovered here only
if the new calls are outside. The other case uses third_free. -/
theorem residual (lost : w+H ≤ V+z) (s : 16*z ≤ q)
    (unit : 1 ≤ z) (failed : p < H-q/2) :
    3*q/8 + (w-x) < V-x-p := by linarith

theorem funded (cut : z = 1+d-w) (gap : 3*q/8 + (w-x) < V-x-p)
    (s : 16*z ≤ q) (unit : 1 ≤ z)
    (bought : x ≤ w) (bill : P ≤ x+p) :
    1+d-x + q + z ≤ 4*(V-P) := by linarith

theorem extra_inside (gap : 3*q/8 + (w-x) < V-x-p)
    (s : 16*z ≤ q) (unit : 1 ≤ z) (bill : P ≤ w+p) :
    q+z ≤ 3*(V-P) := by linarith

theorem projection (tiny : 1+d ≤ M/50000) (scale : 64*q ≤ M)
    (pos : 0 ≤ q) (bill : P ≤ d+4*q+(V-M)) :
    P ≤ V-M/2 := by linarith

theorem late (lost : w+H ≤ V+z) (tiny : z ≤ M/50000)
    (pos : 0 ≤ M) (bill : P ≤ w+H-M/128) :
    256*(V-P) ≥ M := by linarith

end Direct.Twin
