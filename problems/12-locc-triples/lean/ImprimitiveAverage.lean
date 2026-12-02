import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace LOCC.ImprimitiveAverage

section Numerators

variable {R : Type*} [CommRing R]

/-- Denominator of the two-by-two complex Cramer system. Conjugate
    variables are separate, so this polynomial identity also holds before
    interpreting them as actual complex conjugates. -/
theorem cramer_denominator
    (a aBar c cBar g gInv s : R) (sign : s = -1 ∨ s = 1) :
    let A := a + s * cBar
    let ABar := aBar + s * c
    let E := gInv * a - s * g * cBar
    let EBar := g * aBar - s * gInv * c
    ABar * E - A * EBar =
      (gInv - g) * (a * aBar + c * cBar) +
        2 * s * (gInv * a * c - g * aBar * cBar) := by
  rcases sign with rfl | rfl <;> dsimp <;> ring

/-- Linear-in-w numerator of b*c*z - a*d*conj(z) when z is recovered
    from the orthogonality equations. This excludes the separate term
    -a*c*w in the graph score. -/
theorem linear_numerator
    (a aBar b bBar c cBar d dBar g gInv s : R)
    (sign : s = -1 ∨ s = 1) :
    let A := a + s * cBar
    let ABar := aBar + s * c
    let E := gInv * a - s * g * cBar
    let EBar := g * aBar - s * gInv * c
    let BBar := bBar - s * dBar
    let FBar := g * (bBar + s * dBar)
    b * c * (-E * BBar + A * FBar) -
        a * d * (EBar * BBar - ABar * FBar) =
      a * c * ((g - gInv) * (b * bBar + d * dBar) +
          s * (g + gInv) * (b * dBar + d * bBar)) +
        2 * s * g * (c * cBar * b * bBar + a * aBar * d * dBar) := by
  rcases sign with rfl | rfl <;> dsimp <;> ring

/-- Antilinear-in-w numerator after incorporating the separate term
    -b*d*conj(w). Unlike the denominator, this depends on the twist
    only by the displayed scalar factor. -/
theorem antilinear_numerator
    (a aBar b c cBar d g gInv s : R) (sign : s = -1 ∨ s = 1) :
    let A := a + s * cBar
    let ABar := aBar + s * c
    let E := gInv * a - s * g * cBar
    let EBar := g * aBar - s * gInv * c
    let B := b - s * d
    let F := gInv * (b + s * d)
    let Δ := ABar * E - A * EBar
    b * c * (-E * B + A * F) -
        a * d * (EBar * B - ABar * F) - b * d * Δ =
      2 * s * (gInv * a * c + g * aBar * cBar) * b * d +
        s * (g + gInv) * (c * cBar * b^2 + a * aBar * d^2) := by
  rcases sign with rfl | rfl <;> dsimp <;> ring

end Numerators

/-- Real component of the factored linear numerator after division by g.
    Here p+i*q is a*c/g, h+i*r is g, K is Re(b*conj(d)), and the two
    remaining variables stand for real sums of squared moduli. -/
theorem real_part_of_factored_numerator (p q r h K bsum cross s : ℝ) :
    (((⟨p, q⟩ : ℂ) * ⟨4 * s * h * K, 2 * r * bsum⟩) +
      ⟨2 * s * cross, 0⟩).re =
        -2 * r * q * bsum + 4 * s * h * p * K + 2 * s * cross := by
  change p * (4 * s * h * K) - q * (2 * r * bsum) + 2 * s * cross = _
  ring

/-- The row-norm constraints convert the two remaining squared-modulus
    sums to the expressions in L = |a|²+|c|². -/
theorem normalize_real_part (p q r h K na nb nc nd s : ℝ)
    (first : na + nb = 1) (second : nc + nd = 1) :
    -2 * r * q * (nb + nd) + 4 * s * h * p * K +
        2 * s * (nc * nb + na * nd) =
      -2 * r * q * (2 - (na + nc)) + 4 * s * h * p * K +
        2 * s * (na + nc - 2 * (na * nc)) := by
  have hb : nb = 1 - na := by rw [← first]; ring
  have hd : nd = 1 - nc := by rw [← second]; ring
  rw [hb, hd]
  ring

/-- Signed-mean cancellation before division by δ_s = -L*r+2*s*q.
    The sign of the q term in (r+s*q) is essential. -/
theorem cleared_average (p q r h K L P s : ℝ)
    (sign : s = -1 ∨ s = 1) (phase_norm : r^2 + h^2 = 1)
    (product_norm : p^2 + q^2 = P) :
    (r + s * q) * (-L * r + 2 * s * q) +
        (s / 2) *
          (-2 * r * q * (2 - L) + 4 * s * h * p * K + 2 * s * (L - 2 * P)) =
      L * h^2 - 2 * p^2 + 2 * h * p * K := by
  have cancellation :
      ((r + s * q) * (-L * r + 2 * s * q) +
          (s / 2) *
            (-2 * r * q * (2 - L) + 4 * s * h * p * K + 2 * s * (L - 2 * P))) -
          (L * h^2 - 2 * p^2 + 2 * h * p * K) =
        -L * (r^2 + h^2 - 1) + 2 * (p^2 + q^2 - P) := by
    rcases sign with rfl | rfl <;> ring
  rw [phase_norm, product_norm, sub_self, sub_self, mul_zero, mul_zero, add_zero]
    at cancellation
  exact sub_eq_zero.mp cancellation

#print axioms cramer_denominator
#print axioms linear_numerator
#print axioms antilinear_numerator
#print axioms real_part_of_factored_numerator
#print axioms normalize_real_part
#print axioms cleared_average

end LOCC.ImprimitiveAverage
