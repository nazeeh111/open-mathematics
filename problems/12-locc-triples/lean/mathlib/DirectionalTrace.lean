import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

namespace LOCC.DirectionalTrace

/-- A trace constant on cyclic permutations is constant on conjugates. -/
private theorem trace_conjugate {G : Type*} [Group G] (trace : G → ℝ)
    (cyclic : ∀ a b, trace (a*b) = trace (b*a)) (a b : G) :
    trace (a*b*a⁻¹) = trace b := by
  rw [cyclic (a*b) a⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The paired word expansion of the two directional traces. The group
    product is matrix multiplication in the orthogonal-group application.
    Here H is R⁻¹S, so H⁻¹ is S⁻¹R. -/
theorem directional_words {G : Type*} [Group G] (trace : G → ℝ)
    (cyclic : ∀ a b, trace (a*b) = trace (b*a))
    (inverse : ∀ a, trace a⁻¹ = trace a) (R S : G) :
    ( trace (R * S * R⁻¹ * S)
      - trace (R * R)
      - trace (R * S⁻¹ * R⁻¹ * S)
      + trace (R * S⁻¹ * S⁻¹ * R)
      - trace (R⁻¹ * S * R⁻¹ * S)
      + trace (1)
      + trace (R⁻¹ * S⁻¹ * R⁻¹ * S)
      - trace (R⁻¹ * S⁻¹ * S⁻¹ * R)) +
    ( trace (R * S * S * R⁻¹)
      - trace (R * S * R * S⁻¹)
      - trace (1)
      + trace (R * S⁻¹ * R * S⁻¹)
      - trace (R⁻¹ * S * S * R⁻¹)
      + trace (R⁻¹ * S * R * S⁻¹)
      + trace (R⁻¹ * R⁻¹)
      - trace (R⁻¹ * S⁻¹ * R * S⁻¹)) = 0 := by
  have square_word : S ^ (2 : ℤ) = S * S := by
    change S ^ ((2 : ℕ) : ℤ) = S * S
    rw [zpow_natCast, pow_two]
  have h0 : trace (R * S * S * R⁻¹) = trace (R⁻¹ * S⁻¹ * S⁻¹ * R) := by
    calc
      _ = trace ((R * R) * (R⁻¹ * S⁻¹ * S⁻¹ * R)⁻¹ * (R * R)⁻¹) := by
        congr 1
        group
        simp only [square_word, mul_assoc]
      _ = trace (R⁻¹ * S⁻¹ * S⁻¹ * R)⁻¹ := trace_conjugate trace cyclic _ _
      _ = _ := inverse _
  have h1 : trace (R * S * R * S⁻¹) = trace (R⁻¹ * S⁻¹ * R⁻¹ * S) := by
    calc
      _ = trace ((S) * (R⁻¹ * S⁻¹ * R⁻¹ * S)⁻¹ * (S)⁻¹) := by
        congr 1
        group
      _ = trace (R⁻¹ * S⁻¹ * R⁻¹ * S)⁻¹ := trace_conjugate trace cyclic _ _
      _ = _ := inverse _
  have h3 : trace (R * S⁻¹ * R * S⁻¹) = trace (R⁻¹ * S * R⁻¹ * S) := by
    calc
      _ = trace ((R) * (R⁻¹ * S * R⁻¹ * S)⁻¹ * (R)⁻¹) := by
        congr 1
        group
      _ = trace (R⁻¹ * S * R⁻¹ * S)⁻¹ := trace_conjugate trace cyclic _ _
      _ = _ := inverse _
  have h4 : trace (R⁻¹ * S * S * R⁻¹) = trace (R * S⁻¹ * S⁻¹ * R) := by
    calc
      _ = trace (R * S⁻¹ * S⁻¹ * R)⁻¹ := by
        congr 1
        group
        simp only [square_word, mul_assoc]
      _ = _ := inverse _
  have h5 : trace (R⁻¹ * S * R * S⁻¹) = trace (R * S⁻¹ * R⁻¹ * S) := by
    calc
      _ = trace ((R⁻¹ * S) * (R * S⁻¹ * R⁻¹ * S) * (R⁻¹ * S)⁻¹) := by
        congr 1
        group
      _ = trace (R * S⁻¹ * R⁻¹ * S) := trace_conjugate trace cyclic _ _
  have h6 : trace (R⁻¹ * R⁻¹) = trace (R * R) := by
    calc
      _ = trace (R * R)⁻¹ := by
        congr 1
        group
      _ = _ := inverse _
  have h7 : trace (R⁻¹ * S⁻¹ * R * S⁻¹) = trace (R * S * R⁻¹ * S) := by
    calc
      _ = trace ((R⁻¹) * (R * S * R⁻¹ * S)⁻¹ * (R⁻¹)⁻¹) := by
        congr 1
        group
      _ = trace (R * S * R⁻¹ * S)⁻¹ := trace_conjugate trace cyclic _ _
      _ = _ := inverse _
  rw [h0, h1, h3, h4, h5, h6, h7]
  abel

#print axioms directional_words

end LOCC.DirectionalTrace
