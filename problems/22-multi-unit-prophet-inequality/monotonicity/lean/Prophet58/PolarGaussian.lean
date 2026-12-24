import Prophet58.PolarFinite
import Mathlib.Data.Real.Pi.Bounds

/-! Comparing the finite witnesses to the actual Gaussian coefficient. -/
namespace Prophet58.Polar
noncomputable section
open Real

theorem gaussian :
    Real.sqrt (7/(108*π)) < (14367:ℝ)/100000 := by
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 14367/100000),div_lt_iff₀ (by positivity)]
  linarith only [Real.pi_gt_d4]

theorem failure :
    Real.sqrt (7/(108*π)) * Real.sqrt ((1/20:ℝ)*32) < sSup (Gate.attainable 6 30 (1/20)) ∧
    Real.sqrt (7/(108*π)) * Real.sqrt ((1/20:ℝ)*34) < sSup (Gate.attainable 6 32 (1/20)) := by
  have a : Real.sqrt (7/(108*π)) < (143724:ℝ)/1000000 :=
    gaussian.trans (by norm_num)
  exact ⟨(mul_lt_mul_of_pos_right gaussian (by positivity)).trans counter32,
    (mul_lt_mul_of_pos_right a (by positivity)).trans counter34⟩

end
end Prophet58.Polar
