import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring

namespace LOCC.SpinCrossing

/-- The three squared norms are ordered by their complementary label:
    |a₁₂|², |a₀₂|², |a₀₁|². -/
def cubic (g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ : ℝ) : ℝ :=
  g₀ * g₁ * g₂ - g₀ * n₁₂ - g₁ * n₀₂ - g₂ * n₀₁

theorem rankOneCubicNonpositive (g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ : ℝ)
    (h₀ : 0 ≤ g₀) (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂)
    (h₁₂ : n₁₂ = g₁ * g₂) (h₀₂ : n₀₂ = g₀ * g₂)
    (h₀₁ : n₀₁ = g₀ * g₁) :
    cubic g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ ≤ 0 := by
  have endpoint :
      cubic g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ = -(2 * g₀ * g₁ * g₂) := by
    rw [h₁₂, h₀₂, h₀₁, cubic]
    ring
  rw [endpoint]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h₀) h₁) h₂)

theorem twoSidedZeros (f : ℝ → ℝ) (continuous : Continuous f)
    {left right : ℝ} (left_negative : left < 0)
    (right_positive : 0 < right) (center_positive : 0 < f 0)
    (left_nonpositive : f left ≤ 0) (right_nonpositive : f right ≤ 0) :
    ∃ s t, s ∈ Set.Icc left 0 ∧ t ∈ Set.Icc 0 right ∧
      s < 0 ∧ 0 < t ∧ f s = 0 ∧ f t = 0 := by
  obtain ⟨s, hs, fs⟩ := intermediate_value_Icc left_negative.le continuous.continuousOn
    ⟨left_nonpositive, center_positive.le⟩
  obtain ⟨t, ht, ft⟩ := intermediate_value_Icc' right_positive.le continuous.continuousOn
    ⟨right_nonpositive, center_positive.le⟩
  have s_ne_zero : s ≠ 0 := by
    rintro rfl
    exact center_positive.ne' fs
  have t_ne_zero : t ≠ 0 := by
    rintro rfl
    exact center_positive.ne' ft
  exact ⟨s, t, hs, ht, lt_of_le_of_ne hs.2 s_ne_zero,
    lt_of_le_of_ne ht.1 t_ne_zero.symm, fs, ft⟩

/-- The two cubic roots can be scaled by positive complementary weights.
    The entrywise identity applies to every entry of the affine effect. -/
theorem complementaryWeights {s t : ℝ} (hs : s < 0) (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      (∀ x h : ℝ, a * (x + s * h) + b * (x + t * h) = x) := by
  have gap : 0 < t - s := sub_pos.mpr (hs.trans ht)
  have gap_ne := gap.ne'
  let a := t / (t - s)
  let b := -s / (t - s)
  have sum : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← sub_eq_add_neg, div_self gap_ne]
  have moment : a * s + b * t = 0 := by
    dsimp [a, b]
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← add_div]
    have numerator : t * s + -s * t = 0 := by ring
    rw [numerator, zero_div]
  refine ⟨a, b, div_pos ht gap, div_pos (neg_pos.mpr hs) gap, sum, ?_⟩
  intro x h
  calc
    a * (x + s * h) + b * (x + t * h) = (a + b) * x + (a * s + b * t) * h := by ring
    _ = x := by simp [sum, moment]

/-- Scaling the effect scales each diagonal linearly and each Gram squared
    norm quadratically, so it preserves every zero of the cubic. -/
theorem cubicScaling (k g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ : ℝ) :
    cubic (k * g₀) (k * g₁) (k * g₂) (k^2 * n₁₂) (k^2 * n₀₂) (k^2 * n₀₁) =
      k^3 * cubic g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ := by
  unfold cubic
  ring

/-- For every continuous Gram path, rank-one endpoints with nonnegative
    diagonals and a strictly positive center produce one root on each side.
    The positive weights close the affine path entry by entry. -/
theorem gramCrossing (g₀ g₁ g₂ n₁₂ n₀₂ n₀₁ : ℝ → ℝ)
    (g₀_cont : Continuous g₀) (g₁_cont : Continuous g₁) (g₂_cont : Continuous g₂)
    (n₁₂_cont : Continuous n₁₂) (n₀₂_cont : Continuous n₀₂) (n₀₁_cont : Continuous n₀₁)
    {left right : ℝ} (left_negative : left < 0) (right_positive : 0 < right)
    (endpoint : ∀ t ∈ ({left, right} : Set ℝ),
      0 ≤ g₀ t ∧ 0 ≤ g₁ t ∧ 0 ≤ g₂ t ∧
      n₁₂ t = g₁ t * g₂ t ∧ n₀₂ t = g₀ t * g₂ t ∧ n₀₁ t = g₀ t * g₁ t)
    (center : 0 < cubic (g₀ 0) (g₁ 0) (g₂ 0) (n₁₂ 0) (n₀₂ 0) (n₀₁ 0)) :
    ∃ s t a b : ℝ, s ∈ Set.Icc left 0 ∧ t ∈ Set.Icc 0 right ∧
      s < 0 ∧ 0 < t ∧
      cubic (g₀ s) (g₁ s) (g₂ s) (n₁₂ s) (n₀₂ s) (n₀₁ s) = 0 ∧
      cubic (g₀ t) (g₁ t) (g₂ t) (n₁₂ t) (n₀₂ t) (n₀₁ t) = 0 ∧
      0 < a ∧ 0 < b ∧ a + b = 1 ∧
      (∀ x h : ℝ, a * (x + s * h) + b * (x + t * h) = x) := by
  let f (t : ℝ) := cubic (g₀ t) (g₁ t) (g₂ t) (n₁₂ t) (n₀₂ t) (n₀₁ t)
  have continuous : Continuous f :=
    ((((g₀_cont.mul g₁_cont).mul g₂_cont).sub (g₀_cont.mul n₁₂_cont)).sub
      (g₁_cont.mul n₀₂_cont)).sub (g₂_cont.mul n₀₁_cont)
  have bound (t : ℝ) (ht : t ∈ ({left, right} : Set ℝ)) : f t ≤ 0 := by
    obtain ⟨d₀, d₁, d₂, m₁₂, m₀₂, m₀₁⟩ := endpoint t ht
    exact rankOneCubicNonpositive _ _ _ _ _ _ d₀ d₁ d₂ m₁₂ m₀₂ m₀₁
  obtain ⟨s, t, hs, ht, s_negative, t_positive, fs, ft⟩ :=
    twoSidedZeros f continuous left_negative right_positive center
      (bound left (by simp)) (bound right (by simp))
  obtain ⟨a, b, ha, hb, sum, closure⟩ := complementaryWeights s_negative t_positive
  exact ⟨s, t, a, b, hs, ht, s_negative, t_positive, fs, ft, ha, hb, sum, closure⟩

#print axioms rankOneCubicNonpositive
#print axioms twoSidedZeros
#print axioms complementaryWeights
#print axioms cubicScaling
#print axioms gramCrossing

end LOCC.SpinCrossing
