import Std.Tactic

namespace LOCC.SpinDetector

/-- Integer-scaled symmetric two-by-two matrix. -/
structure SymmetricTwo where
  a : Int
  b : Int
  c : Int

def determinant (m : SymmetricTwo) : Int := m.a * m.c - m.b * m.b

def form (m : SymmetricTwo) (x y : Int) : Int :=
  m.a * (x * x) + 2 * (m.b * (x * y)) + m.c * (y * y)

/-- Completing the square without division, suitable for scaled data. -/
theorem scaled_square_identity (m : SymmetricTwo) (x y : Int) :
    m.a * form m x y = (m.a * x + m.b * y) * (m.a * x + m.b * y) +
      determinant m * (y * y) := by
  simp only [form, determinant, Int.mul_add, Int.add_mul, Int.sub_mul]

  have two : (2 : Int) = 1 + 1 := rfl
  rw [two, Int.add_mul, Int.one_mul, Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

private theorem square_positive (x : Int) (nonzero : x ≠ 0) : 0 < x * x := by
  by_cases positive : 0 < x
  · exact Int.mul_pos positive positive
  · have negative : x < 0 := by omega
    exact Int.mul_pos_of_neg_of_neg negative negative

private theorem square_nonnegative (x : Int) : 0 ≤ x * x := by
  by_cases nonzero : x = 0
  · simp [nonzero]
  · exact Int.le_of_lt (square_positive x nonzero)

/-- Strict Sylvester criterion for integer-scaled coordinates. -/
theorem positive_of_minors (m : SymmetricTwo) (leading : 0 < m.a)
    (det : 0 < determinant m) (x y : Int) (nonzero : x ≠ 0 ∨ y ≠ 0) :
    0 < form m x y := by
  have identity := scaled_square_identity m x y
  have scaled_positive : 0 < m.a * form m x y := by
    rw [identity]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := nonzero.resolve_right (fun hn => hn hy)
      have ax := Int.mul_ne_zero (by omega : m.a ≠ 0) hx
      simpa [hy] using square_positive (m.a * x) ax
    · have second := Int.mul_pos det (square_positive y hy)
      have first := square_nonnegative (m.a * x + m.b * y)
      omega
  by_cases h : 0 < form m x y
  · exact h
  · have contradictory := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.le_of_lt leading) (by omega : form m x y ≤ 0)
    omega

/-- Common positive denominator of the two restricted margins
    M - Gram/4 from spin-fixture.py. -/
def fixtureDenominator : Int := 176127669116100

def aliceMarginNumerator : SymmetricTwo :=
  ⟨106281009904878, 36323119217688, 45089051018255⟩

def bobMarginNumerator : SymmetricTwo :=
  ⟨46183785091758, 3492055973952, 88821047236175⟩

theorem fixture_positive_minors :
    0 < fixtureDenominator ∧ 0 < aliceMarginNumerator.a ∧
      0 < determinant aliceMarginNumerator ∧ 0 < bobMarginNumerator.a ∧
      0 < determinant bobMarginNumerator := by
  decide

theorem fixture_positive_forms (x y : Int) (nonzero : x ≠ 0 ∨ y ≠ 0) :
    0 < form aliceMarginNumerator x y ∧ 0 < form bobMarginNumerator x y := by
  obtain ⟨_, aliceLeading, aliceDet, bobLeading, bobDet⟩ := fixture_positive_minors
  exact ⟨positive_of_minors _ aliceLeading aliceDet x y nonzero,
    positive_of_minors _ bobLeading bobDet x y nonzero⟩

end LOCC.SpinDetector
