import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Continuity for applying the intermediate value theorem to real polynomials. -/

open Polynomial
namespace Direct.PolySign

theorem wave_eval_continuous (p : Polynomial ℝ) : Continuous (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact continuous_const.mul (continuous_id.pow n)

end Direct.PolySign
