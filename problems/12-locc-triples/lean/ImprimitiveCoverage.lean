import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LOCC.ImprimitiveCoverage

/-- A lower bound on the graph sign expression when the absolute angle
    parameter lies below the product threshold. -/
theorem graph_expression_nonnegative (p q h u ρ : ℝ)
    (p_nonnegative : 0 ≤ p) (q_nonnegative : 0 ≤ q)
    (cap : p*q + h ≤ 1) (rho_bound : |ρ| ≤ h) (angle_bound : |u| ≤ p*q) :
    0 ≤ p^2 + q^2 - 2*u^2 + 2*u*ρ := by
  let k := p*q
  have sum_bound : 2*k ≤ p^2 + q^2 := by
    dsimp [k]
    nlinarith only [sq_nonneg (p-q)]
  have u_nonnegative : 0 ≤ |u| := abs_nonneg _
  have square_bound : u^2 ≤ k^2 := by
    have square_product := mul_nonneg (sub_nonneg.mpr angle_bound)
      (add_nonneg (mul_nonneg p_nonnegative q_nonnegative) u_nonnegative)
    change 0 ≤ (k - |u|) * (k + |u|) at square_product
    nlinarith only [square_product, sq_abs u]
  have overlap_bound : -(k*h) ≤ u*ρ := by
    have product_bound : |u*ρ| ≤ k*h := by
      rw [abs_mul]
      exact mul_le_mul angle_bound rho_bound (abs_nonneg _) (mul_nonneg p_nonnegative q_nonnegative)
    exact (neg_le_neg product_bound).trans (neg_abs_le _)
  have remaining : 0 ≤ k - k^2 - k*h := by
    have product := mul_nonneg (mul_nonneg p_nonnegative q_nonnegative) (sub_nonneg.mpr cap)
    change 0 ≤ k * (1 - (k + h)) at product
    nlinarith only [product]
  linarith

/-- The negative sign forces the strict angular bound. The result does
    not need additional constraints on the overlap or phases. -/
theorem product_lt_abs_of_negative (p q h u ρ : ℝ)
    (p_nonnegative : 0 ≤ p) (q_nonnegative : 0 ≤ q)
    (cap : p*q + h ≤ 1) (rho_bound : |ρ| ≤ h)
    (negative : p^2 + q^2 - 2*u^2 + 2*u*ρ < 0) :
    p*q < |u| := by
  by_contra not_strict
  exact not_le_of_gt negative (graph_expression_nonnegative p q h u ρ
    p_nonnegative q_nonnegative cap rho_bound (le_of_not_gt not_strict))

/-- Coordinate identity for cos²(α−β)−cos²β = sin α sin(2β−α).
    Set (x,y) = (cos α,sin α) and (X,Y) = (cos β,sin β). -/
theorem angular_coordinate_identity (x y X Y : ℝ) (unit : x^2 + y^2 = 1) :
    (x*X + y*Y)^2 - X^2 = y * (2*X*Y*x - (X^2 - Y^2)*y) := by
  have difference :
      ((x*X + y*Y)^2 - X^2) - y * (2*X*Y*x - (X^2 - Y^2)*y) =
        (x^2 + y^2 - 1)*X^2 := by ring
  rw [unit, sub_self, zero_mul] at difference
  exact sub_eq_zero.mp difference

/-- The exact two-coordinate Cauchy identity on two real unit circles. -/
theorem unit_pair_gap (p q r s : ℝ)
    (first_unit : p^2 + r^2 = 1) (second_unit : q^2 + s^2 = 1) :
    1 - (p*q + r*s)^2 = (p*s-r*q)^2 := by
  calc
    _ = (p^2 + r^2) * (q^2 + s^2) - (p*q + r*s)^2 := by rw [first_unit, second_unit, mul_one]
    _ = _ := by ring

theorem unit_pair_product_sum_le_one (p q r s : ℝ)
    (first_unit : p^2 + r^2 = 1) (second_unit : q^2 + s^2 = 1) :
    p*q + r*s ≤ 1 := by
  have square_gap : 0 ≤ 1 - (p*q + r*s)^2 := by
    rw [unit_pair_gap p q r s first_unit second_unit]
    exact sq_nonneg _
  by_contra h
  have above : 1 < p*q + r*s := lt_of_not_ge h
  have product : 0 < (p*q + r*s - 1) * (p*q + r*s + 1) :=
    mul_pos (sub_pos.mpr above) (by linarith)
  nlinarith only [product, square_gap]

/-- A nonpositive mean guarantees that one of the two candidates is
    nonpositive. -/
theorem one_nonpositive_of_mean (a b : ℝ) (average : (a+b)/2 ≤ 0) :
    a ≤ 0 ∨ b ≤ 0 := by
  by_cases ha : a ≤ 0
  · exact Or.inl ha
  · exact Or.inr (by linarith [lt_of_not_ge ha])

/-- The line CX+SY=C intersects the closed unit disk in the chord from
    (1,0) to (C²−S², 2CS), with the stated affine parameter. -/
theorem tag_phase_chord (C S X Y : ℝ) (unit : C^2 + S^2 = 1)
    (S_positive : 0 < S) (disk : X^2 + Y^2 ≤ 1) (line : C*X + S*Y = C) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      X = 1 + t * (C^2 - S^2 - 1) ∧ Y = t * (2*C*S) := by
  let t := (1 - X) / (2*S^2)
  have square_positive : 0 < S^2 := pow_pos S_positive _
  have denom_ne : 2*S^2 ≠ 0 := mul_ne_zero (by norm_num) square_positive.ne'
  have t_mul : t * (2*S^2) = 1 - X := div_mul_cancel₀ _ denom_ne
  have x_coord : X = 1 - 2*S^2*t := by nlinarith only [t_mul]
  have y_coord : Y = 2*C*S*t := by
    apply mul_left_cancel₀ S_positive.ne'
    rw [x_coord] at line
    nlinarith only [line]
  have expansion : X^2 +Y^2 - 1 = 4*S^2 * (t*(t-1)) := by
    rw [x_coord, y_coord]
    calc
      _ = 4*S^2 * (t*(t-1)) + 4*S^2*t^2*(C^2+S^2-1) := by ring
      _ = _ := by rw [unit]; ring
  have product_nonpositive : t*(t-1) ≤ 0 := by
    have scaled_nonpositive : 4*S^2 * (t*(t-1)) ≤ 0 := by
      rw [← expansion]
      linarith
    exact nonpos_of_mul_nonpos_right scaled_nonpositive (mul_pos (by norm_num) square_positive)
  have t_nonnegative : 0 ≤ t := by
    apply le_of_not_gt
    intro t_negative
    have factor_negative : t-1 < 0 := sub_neg.mpr (t_negative.trans zero_lt_one)
    exact (not_lt_of_ge product_nonpositive) (mul_pos_of_neg_of_neg t_negative factor_negative)
  have t_at_most_one : t ≤ 1 := by
    apply le_of_not_gt
    intro above
    exact (not_lt_of_ge product_nonpositive) (mul_pos (zero_lt_one.trans above) (sub_pos.mpr above))
  refine ⟨t, ⟨t_nonnegative, t_at_most_one⟩, ?_, ?_⟩
  · have endpoint : C^2 - S^2 - 1 = -(2*S^2) := by linarith only [unit]
    rw [x_coord, endpoint]
    ring
  · rw [y_coord]
    ring

/-- Intermediate value for either orientation of the endpoint bracket.
    The target may in particular be a prescribed cosine. -/
theorem chord_target_crossing (f : ℝ → ℝ) (target : ℝ)
    (continuous : ContinuousOn f (Set.Icc 0 1))
    (bracket : (f 0 ≤ target ∧ target ≤ f 1) ∨ (f 1 ≤ target ∧ target ≤ f 0)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = target := by
  rcases bracket with h | h
  · exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) continuous h
  · exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) continuous h

#print axioms graph_expression_nonnegative
#print axioms product_lt_abs_of_negative
#print axioms angular_coordinate_identity
#print axioms unit_pair_gap
#print axioms unit_pair_product_sum_le_one
#print axioms one_nonpositive_of_mean
#print axioms tag_phase_chord
#print axioms chord_target_crossing

end LOCC.ImprimitiveCoverage
