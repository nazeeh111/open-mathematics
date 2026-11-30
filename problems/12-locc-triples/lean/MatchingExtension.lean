import Clifford
import SpinDetector

namespace LOCC.MatchingExtension

def signed [Neg A] (positive : Bool) (x : A) : A := if positive then x else -x

/-- No selected signs from opposite pairs can sum to zero when the two
    underlying phases are neither equal nor opposite. The phases can
    already be conjugated, as in the two overlap equations. -/
theorem opposite_pairs_do_not_cancel [Zero A] [Add A] [Neg A]
    (sum_zero : ∀ x y : A, x + y = 0 → x = -y)
    (neg_neg : ∀ x : A, -(-x) = x)
    (d e : A) (distinct : d ≠ e) (not_opposite : d ≠ -e)
    (left right : Bool) : signed left d + signed right e ≠ 0 := by
  intro overlaps
  have h := sum_zero _ _ overlaps
  cases left <;> cases right <;> simp only [signed, Bool.false_eq_true, if_false,
    if_true, neg_neg] at h
  · exact not_opposite (by simpa only [neg_neg] using congrArg (fun x : A => -x) h)
  · exact distinct (by simpa only [neg_neg] using congrArg (fun x : A => -x) h)
  · exact distinct h
  · exact not_opposite h

/-- The symmetric overlap gives s=t. The other overlap then vanishes only
    for the zero pair when its two occupied cells come from these phases.
    A missing cell can be represented by amplitude zero. -/
theorem occupied_cell_amplitudes_zero [Zero A] [Add A] [Sub A] [Neg A] [Mul A]
    (sum_zero : ∀ x y : A, x + y = 0 → x = -y)
    (neg_neg : ∀ x : A, -(-x) = x)
    (sub_zero : ∀ x y : A, x - y = 0 → x = y)
    (add_mul : ∀ x y z : A, (x + y) * z = x * z + y * z)
    (product_zero : ∀ x y : A, x ≠ 0 → x * y = 0 → y = 0)
    (d e s t : A) (distinct : d ≠ e) (not_opposite : d ≠ -e)
    (left right : Bool) (symmetric_overlap : s - t = 0)
    (phase_overlap : signed left d * s + signed right e * t = 0) :
    s = 0 ∧ t = 0 := by
  have same := sub_zero s t symmetric_overlap
  subst t
  rw [← add_mul] at phase_overlap
  have h := product_zero _ _ (opposite_pairs_do_not_cancel sum_zero neg_neg
    d e distinct not_opposite left right) phase_overlap
  exact ⟨h, h⟩

open LOCC.Clifford

/-- All four signs for the matching example after clearing denominator 5
    and conjugating z=(3+4i)/5. -/
theorem rational_matching_signs :
    ∀ left right : Bool,
      add (if left then (5, 0) else (-5, 0)) (if right then (3, -4) else (-3, 4)) ≠ (0, 0) := by
  decide

open LOCC.SpinDetector

/-- Numerator of T_Eᵀ T_E - (6/5)I at positive denominator 91125. -/
def graphMargin : SymmetricTwo := ⟨925135, -693795, 527265⟩

theorem graph_numerator_entries :
    graphMargin.a = 5 * 206897 - 6 * 18225 ∧
    graphMargin.b = 15 * (-46253) ∧
    graphMargin.c = 45 * 14147 - 6 * 18225 := by
  decide

theorem graph_margin_minors : 0 < graphMargin.a ∧ 0 < determinant graphMargin := by
  decide

theorem graph_margin_positive (x y : Int) (nonzero : x ≠ 0 ∨ y ≠ 0) :
    0 < form graphMargin x y :=
  positive_of_minors _ graph_margin_minors.1 graph_margin_minors.2 x y nonzero

def gaussianNormSquared (value : Gaussian) : Int :=
  value.1 * value.1 + value.2 * value.2

private theorem real_parallelogram (x y : Int) :
    (x + y) * (x + y) + (x + -y) * (x + -y) = 2 * (x * x + y * y) := by
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

theorem gaussian_parallelogram (u v : Gaussian) :
    gaussianNormSquared (add u v) + gaussianNormSquared (add u (neg v)) =
      2 * (gaussianNormSquared u + gaussianNormSquared v) := by
  have realPart := real_parallelogram u.1 v.1
  have imagPart := real_parallelogram u.2 v.2
  simp only [gaussianNormSquared, add, neg]
  omega

/-- Equal total norm and equal sum norm fix the difference norm. -/
theorem difference_norm_eq (u v x y : Gaussian)
    (total : gaussianNormSquared u + gaussianNormSquared v =
      gaussianNormSquared x + gaussianNormSquared y)
    (sum_norm : gaussianNormSquared (add u v) = gaussianNormSquared (add x y)) :
    gaussianNormSquared (add u (neg v)) = gaussianNormSquared (add x (neg y)) := by
  have left := gaussian_parallelogram u v
  have right := gaussian_parallelogram x y
  omega

def crossMass : List (Int × Int) → Int
  | [] => 0
  | (s, t) :: rest => s * t + crossMass rest

def squaredMass : List (Int × Int) → Int
  | [] => 0
  | (s, t) :: rest => s * s + t * t + squaredMass rest

theorem twice_cross_mass_le_squared_mass (amplitudes : List (Int × Int)) :
    2 * crossMass amplitudes ≤ squaredMass amplitudes := by
  induction amplitudes with
  | nil => decide
  | cons pair rest ih =>
    rcases pair with ⟨s, t⟩
    have squared : 0 ≤ (s - t) * (s - t) := by
      by_cases h : 0 ≤ s - t
      · exact Int.mul_nonneg h h
      · have h' : s - t ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm t s] at squared
    simp only [crossMass, squaredMass, Int.mul_add]
    omega

/-- With unit normalization on four coordinates, the aggregate cross mass
    is at most two. Positive scaling permits rational input data. -/
theorem normalized_cross_mass_le_two (amplitudes : List (Int × Int)) (scale : Int)
    (normalization : squaredMass amplitudes ≤ 4 * scale) :
    crossMass amplitudes ≤ 2 * scale := by
  have bound := twice_cross_mass_le_squared_mass amplitudes
  omega

end LOCC.MatchingExtension
