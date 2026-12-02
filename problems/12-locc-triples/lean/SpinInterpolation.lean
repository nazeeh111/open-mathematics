import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

namespace LOCC.SpinInterpolation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a constant-norm rotation, orthogonality of the mixed coefficient
    to the base removes all mixed terms from the squared-norm margin. -/
theorem endpoint_margin_interpolation (base diag off mixed current : V) (t s : ℝ)
    (unit : t^2 + s^2 = 1)
    (expansion : current = t^2 • diag + s^2 • off + (t*s) • mixed)
    (mixed_orthogonal : ⟪base, mixed⟫_ℝ = 0)
    (diag_norm : ‖diag‖ = ‖current‖) (off_norm : ‖off‖ = ‖current‖) :
    ‖base + current‖^2 - 1 =
      t^2 * (‖base + diag‖^2 - 1) + s^2 * (‖base + off‖^2 - 1) := by
  have inner_expansion :
      ⟪base, current⟫_ℝ = t^2 * ⟪base, diag⟫_ℝ + s^2 * ⟪base, off⟫_ℝ := by
    rw [expansion]
    simp [inner_add_right, real_inner_smul_right, mixed_orthogonal]
  rw [norm_add_sq_real base current, norm_add_sq_real base diag, norm_add_sq_real base off,
    inner_expansion, diag_norm, off_norm]
  calc
    _ = t^2 * (‖base‖^2 + 2 * ⟪base, diag⟫_ℝ + ‖current‖^2 - 1) +
        s^2 * (‖base‖^2 + 2 * ⟪base, off⟫_ℝ + ‖current‖^2 - 1) +
        (1-t^2-s^2)*(‖base‖^2 + ‖current‖^2 - 1) := by ring
    _ = _ := by
      have remaining : 1-t^2-s^2 = 0 := by linarith
      rw [remaining, zero_mul, add_zero]

/-- The canonical score is strictly subcritical at every interior
    parameter when its coefficient is positive. -/
theorem canonical_score_lt_one (c t : ℝ) (positive : 0 < c) (interior : t^2 < 1) :
    1 - c*(1-t^2) < 1 := by
  have margin := mul_pos positive (sub_pos.mpr interior)
  linarith

section Graph

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The block graph action has a common phase factor at either sign.
    The argument needs only C=Aq and q(q⁻¹u)=u. -/
theorem graph_phase_factor (A C D : U →ₗ[ℂ] W) (q qInv : U →ₗ[ℂ] U)
    (u : U) (t s sign : ℂ) (sign_square : sign^2 = 1)
    (C_relation : ∀ v, C v = A (q v)) (inverse_on_u : q (qInv u) = u) :
    let graph := (sign * Complex.I) • qInv u
    let phase := t + sign * Complex.I * s
    (t • A u + s • C graph, s • D u - t • D (q graph)) =
      (phase • A u, phase • ((-sign * Complex.I) • D u)) := by
  have turn_square : (sign * Complex.I)^2 = -1 := by
    have imaginary_square : Complex.I^2 = -1 := by rw [pow_two, Complex.I_mul_I]
    rw [mul_pow, sign_square, imaginary_square, one_mul]
  have upper_scalar : s * (sign * Complex.I) = sign * Complex.I * s := by ring
  have lower_scalar :
      s - t * (sign * Complex.I) = (t + sign * Complex.I * s) * (-sign * Complex.I) := by
    calc
      _ = -(sign * Complex.I)^2 * s - t * (sign * Complex.I) := by rw [turn_square]; ring
      _ = _ := by ring
  dsimp only
  rw [C_relation, LinearMap.map_smul, inverse_on_u, LinearMap.map_smul,
    LinearMap.map_smul, smul_smul, smul_smul, smul_smul,
    ← add_smul, ← sub_smul, upper_scalar, lower_scalar]

/-- For real interpolation parameters and either sign, the common phase
    factor has squared modulus one. -/
theorem graph_phase_unit (t s sign : ℝ) (unit : t^2 + s^2 = 1)
    (sign_square : sign^2 = 1) :
    Complex.normSq ((t : ℂ) + (sign : ℂ) * Complex.I * (s : ℂ)) = 1 := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  calc
    t*t + (sign*s)*(sign*s) = t^2 + sign^2*s^2 := by ring
    _ = 1 := by rw [sign_square, one_mul, unit]

end Graph

theorem canonical_forward_lt_one (t : ℝ) (interior : t^2 < 1) :
    1 - (7560/22223 : ℝ)*(1-t^2) < 1 :=
  canonical_score_lt_one _ t (by norm_num) interior

theorem canonical_reverse_lt_one (t : ℝ) (interior : t^2 < 1) :
    1 - (81720/155561 : ℝ)*(1-t^2) < 1 :=
  canonical_score_lt_one _ t (by norm_num) interior

#print axioms endpoint_margin_interpolation
#print axioms canonical_score_lt_one
#print axioms graph_phase_factor
#print axioms graph_phase_unit
#print axioms canonical_forward_lt_one
#print axioms canonical_reverse_lt_one

end LOCC.SpinInterpolation
