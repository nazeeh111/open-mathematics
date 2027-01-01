import Comparison.ShorterBudget
import Comparison.CapacityTransfer

/-! A clock verified at a larger pass budget can pay for a smaller
one. Only the coefficient of the power price changes. The charge
is evaluated under the policy at the actual budget. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 6400

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {m n k j : ℕ} {s μ C B t D : ℝ}

theorem Line.short_comparison (a : Line k n j s μ C B t)
    (R : reachable n (Support.price k n j s μ) B t (fun x => C*t*x/s))
    (mn : m ≤ n) (cal : Calibration k m) (low : 0 ≤ D)
    (cash : B+sumFee (Support.price k n j s μ) cal.t < deficit cal.t-D) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  let ε := (deficit cal.t-D-(B+sumFee (Support.price k n j s μ) cal.t))/2
  have e : 0 < ε := half_pos (sub_pos.mpr cash)
  obtain ⟨c,i,_,V,_,f⟩ := (a.opening R ε e).realize (mul_div_cancel₀ _ (by positivity))
    (show 0 ≤ C*(1/((n:ℝ)+2))/s from div_nonneg (mul_nonneg a.pos (by positivity)) a.scale.le)
    (fun x _ => by ring) a.free a.first_cost
  refine lt_of_lt_of_le (div_lt_div_of_pos_right (lt_add_of_pos_right D e) (by positivity))
    (f.ready.short_gap ν ν' mn cal ?_ (add_nonneg low e.le))
  intro x hx
  have v := c.mono (n+1) (fun j => f.max j x hx) i
  rw [Clock.const] at v
  change steps c V i (n+1) x ≤ B+ε at v
  rw [actual]
  unfold ε at *
  linarith only [v,cash]

end
end Prophet58.Encounter.Wait

namespace Prophet58.Capacity
open MeasureTheory IID Channel Affine Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 6300

variable {X Y Z R μ A B L U s w χ : ℝ} {m n k r j P : ℕ}

theorem factor_as_power (h : 0 < X) (μ R : ℝ) (j : ℕ) :
    Support.factor R X μ j = μ*X^j / R^(j+1) := by
  unfold Support.factor
  rw [div_pow,pow_succ X]
  rw [div_mul_div_comm,← mul_assoc, mul_comm X (R^(j+1)),mul_div_mul_right _ _ h.ne']

theorem stretch (h : 0 < X) (a : 0 < Y) (p : 0 ≤ R) (t : Y ≤ X*Z)
    (l : 0 ≤ μ) (q : 0 ≤ χ) (j : ℕ) :
    Support.factor R Y μ j * χ ≤ Support.factor R X (μ*Z^j*χ) j := by
  rw [factor_as_power a,factor_as_power h,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg p _)
  have v := pow_le_pow_left₀ a.le t j
  rw [mul_pow] at v
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v l) q).trans_eq (by ring)

theorem short_price (k r : ℕ) (t : (n:ℝ)+2 ≤ ((m:ℝ)+2)*Z)
    (l : 0 ≤ μ) (q : 0 ≤ χ) (j : ℕ) :
    Support.factor (k+1) (n+2) (inUnits r k j μ) j * χ ≤
      Support.factor (k+1) (m+2) (inUnits r k j (μ*Z^j*χ)) j := by
  have u : 0 ≤ inUnits r k j μ := by unfold inUnits;positivity
  rw [show inUnits r k j (μ*Z^j*χ) = inUnits r k j μ*Z^j*χ by unfold inUnits;ring]
  exact stretch (by positivity) (by positivity) (by positivity) t u q j

#print axioms Prophet58.Encounter.Wait.Line.short_comparison
#print axioms short_price
end
end Prophet58.Capacity
