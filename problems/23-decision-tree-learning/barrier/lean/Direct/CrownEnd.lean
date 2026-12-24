import Direct.CrownRoute
import Direct.CrownHorizon

/-! A certified answer budget for a fresh strategy implies weakly proper output. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {k n r m : ℕ}

omit [DecidableEq I] [Fintype I] in
theorem Predict.relax {t : Fan.DT I} (h : Predict n k t) (e : k ≤ r) : Predict n r t := by
  cases h with
  | cutoff => exact .cutoff ..
  | leaf => exact .leaf ..
  | ask a b p => exact .ask a b (by omega)

/-- Uniform accuracy and explicit leaf count from a finite through budget.
The comparator may be chosen independently of the adaptive strategy. -/
theorem output_bound {t u : Fan.DT I} (ok : Fan.fresh t)
    (agree : t.run = u.run) (maxLeaves : u.leaves ≤ 2^k) (nontrivial : 1 ≤ k)
    (cost : good t.run r) (through : Predict (3*(9*k+m)) r t)
    {e : ℚ} (accuracy : (1/2:ℚ)^m ≤ e) :
    let d := 3*(9*k+m)
    (Fan.trim d t).leaves ≤ 2^d ∧
      Fan.loss (Fan.trim d t) u ≤ (Fintype.card (Input I) : ℚ) * e := by
  have count := comparator u agree.symm
  have le : r ≤ 9*k := by
    have v := budget_power cost k (by omega)
    omega
  obtain ⟨L,E⟩ := adaptive_trim (through.relax le) ok accuracy
  exact ⟨L, by simpa only [Fan.loss,agree] using E⟩

theorem mask_success {f J : Fb I} {S : Finset I} {y : Input I}
    (copy : slice f S y = J) (fee : paid J n) : paid f n := by
  apply fee.more
  rw [← copy]
  exact bank_compare (V_slice _ _ _) (fun _ => U_slice _ _ _ _)

end Direct.Crown
