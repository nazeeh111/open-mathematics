import Cubic.Strict
import Cubic.Lower
import Cubic.Spec

/-!
Use a variable exponent b for the wheel. The endpoint 8/9 gives
the ordinary inequality, and for a nonconstant interaction we can
decrease b strictly. The lower endpoint 2/9 pays for a K₄ component.
-/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S]
  {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Gain for one triangle when the wheel has mean at most x^b. -/
noncomputable def eta (x b : ℝ) : ℝ := x ^ ((b - 8 / 9) / 4)

@[simp] theorem eta_endpoint (x : ℝ) : eta x (8 / 9) = 1 := by
  simp [eta]

theorem eta_pos {x : ℝ} (hx : 0 < x) (b : ℝ) : 0 < eta x b :=
  Real.rpow_pos_of_pos hx _

theorem eta_lt {x b : ℝ} (hx : 1 < x) (hb : b < 8 / 9) : eta x b < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hx (div_neg_of_neg_of_pos (sub_neg.mpr hb) (by norm_num))

theorem four_price {x b : ℝ} (hx : 1 ≤ x) (hb : 2 / 9 ≤ b) :
    1 ≤ eta x b ^ 4 * (x ^ (1 / 9 : ℝ)) ^ 6 := by
  have hp := zero_lt_one.trans_le hx
  unfold eta
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  apply Real.one_le_rpow hx
  norm_num
  linarith

/-- The value displayed in equation (3.5). -/
noncomputable def paperEta (W : Matrix S S ℝ) (μ : S → ℝ) : ℝ :=
  max (K W μ ^ (-1 / 6 : ℝ))
    (wheelEnvelope W μ ^ (1 / 4 : ℝ) / K W μ ^ (2 / 9 : ℝ))

private theorem select_exponent {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r)
    (hu : r ≤ x ^ (8 / 9 : ℝ)) :
    ∃ b : ℝ, 2 / 9 ≤ b ∧ r ≤ x ^ b ∧
      eta x b = max (x ^ (-1 / 6 : ℝ)) (r ^ (1 / 4 : ℝ) / x ^ (2 / 9 : ℝ)) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    rw [Real.one_rpow] at hu
    refine ⟨2 / 9,le_rfl,by rwa [Real.one_rpow],?_⟩
    have hl := Real.rpow_le_one hr.le hu (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simp only [eta,Real.one_rpow,div_one,max_eq_left hl]
  let a := Real.log r / Real.log x
  have hp := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have he : x ^ a = r := by
    rw [Real.rpow_def_of_pos hp]
    dsimp only [a]
    rw [mul_div_cancel₀ _ hlog.ne',Real.exp_log hr]
  have mono : Monotone (eta x) := by
    intro u v huv
    unfold eta
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [huv])
  refine ⟨max (2 / 9) a,le_max_left _ _,
    he.symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _)),?_⟩
  have h₀ : eta x (2 / 9) = x ^ (-1 / 6 : ℝ) := by norm_num [eta]
  have h₁ : eta x a = r ^ (1 / 4 : ℝ) / x ^ (2 / 9 : ℝ) := by
    unfold eta
    rw [show (a - 8 / 9) / 4 = a * (1 / 4) - 2 / 9 by ring,
      Real.rpow_sub hp,Real.rpow_mul hp.le,he]
  rw [mono.map_max,h₀,h₁]

theorem envelope_power (h : Normal W μ) :
    wheelEnvelope W μ ≤ K W μ ^ (8 / 9 : ℝ) := by
  have hk := zero_le_one.trans (one_le_K h)
  apply (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_le_pow.mp
  rw [← Real.rpow_mul_natCast hk,
    show (8 / 9 : ℝ) * ↑(9 : ℕ) = (↑(8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact wheel_pow_of_upper h (envelope_le h)

theorem paper_exponent (h : Normal W μ) :
    ∃ b : ℝ, 2 / 9 ≤ b ∧ (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b ∧
      eta (K W μ) b = paperEta W μ := by
  obtain ⟨b,hb,he,ha⟩ := select_exponent (one_le_K h) (envelope_pos h) (envelope_power h)
  exact ⟨b,hb,(wheel_upper_exact h).trans he,ha⟩

omit [DecidableEq S] in
theorem paperEta_lt (h : Normal W μ) (hv : Varies W μ) : paperEta W μ < 1 := by
  obtain ⟨hK,hw⟩ := wheel_strict_of_upper h hv (envelope_le h)
  have hk := zero_lt_one.trans hK
  have he : wheelEnvelope W μ < K W μ ^ (8 / 9 : ℝ) := by
    apply (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_lt_pow.mp
    rw [← Real.rpow_mul_natCast hk.le,
      show (8 / 9 : ℝ) * ↑(9 : ℕ) = (↑(8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hw
  refine max_lt (Real.rpow_lt_one_of_one_lt_of_neg hK (by norm_num)) ?_
  apply (div_lt_one (Real.rpow_pos_of_pos hk _)).mpr
  have hl := Real.rpow_lt_rpow (envelope_pos h).le he (by norm_num : (0 : ℝ) < 1 / 4)
  rw [← Real.rpow_mul hk.le,show (8 / 9 : ℝ) * (1 / 4) = 2 / 9 by norm_num] at hl
  exact hl

theorem wheel_exponent (h : Normal W μ) (hv : Varies W μ) :
    ∃ b : ℝ, 2 / 9 ≤ b ∧ eta (K W μ) b < 1 ∧
      (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b := by
  obtain ⟨b,hb,he,ha⟩ := paper_exponent h
  exact ⟨b,hb,ha.trans_lt (paperEta_lt h hv),he⟩

end Cubic
