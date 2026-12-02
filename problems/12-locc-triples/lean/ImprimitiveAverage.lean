import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace LOCC.ImprimitiveAverage

open scoped ComplexConjugate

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

private theorem imaginary_div_pure (z : ℂ) (δ : ℝ) (nonzero : δ ≠ 0) :
    (z / (⟨0, 2*δ⟩ : ℂ)).im = -z.re/(2*δ) := by
  rw [Complex.div_im, Complex.normSq_mk]
  dsimp
  field_simp [nonzero]
  ring

/-- The real and imaginary coordinates of the complex numerator give the
    signed average directly after dividing by its imaginary denominator. -/
theorem coordinate_cleared_mean (p q r h K na nb nc nd s : ℝ)
    (sign : s = -1 ∨ s = 1) (phase_norm : r^2 + h^2 = 1)
    (first : na + nb = 1) (second : nc + nd = 1)
    (product_norm : p^2 + q^2 = na * nc) :
    let L := na + nc
    let δ := -L*r + 2*s*q
    let N : ℂ := (⟨p,q⟩ : ℂ) * ⟨4*s*h*K,2*r*(nb+nd)⟩ +
      ⟨2*s*(nc*nb+na*nd),0⟩
    δ ≠ 0 →
      δ * (r - s * ((N / ⟨0,2*δ⟩ - ⟨p,q⟩).im)) =
        L*h^2 - 2*p^2 + 2*h*p*K := by
  dsimp only
  intro nonzero
  let L := na + nc
  let δ := -L*r + 2*s*q
  let N : ℂ := (⟨p,q⟩ : ℂ) * ⟨4*s*h*K,2*r*(nb+nd)⟩ +
      ⟨2*s*(nc*nb+na*nd),0⟩
  change δ * (r - s * ((N / ⟨0,2*δ⟩ - ⟨p,q⟩).im)) =
    L*h^2 - 2*p^2 + 2*h*p*K
  change δ ≠ 0 at nonzero
  rw [Complex.sub_im, imaginary_div_pure N δ nonzero]
  change δ * (r - s * (-N.re/(2*δ) - q)) = _
  have re : N.re = -2*r*q*(2-L) + 4*s*h*p*K + 2*s*(L-2*(na*nc)) := by
    dsimp [N]
    calc
      _ = -2*r*q*(nb+nd) + 4*s*h*p*K + 2*s*(nc*nb+na*nd) := by ring
      _ = _ := normalize_real_part p q r h K na nb nc nd s first second
  calc
    _ = (r+s*q)*δ + (s/2)*N.re := by field_simp [nonzero]; ring
    _ = _ := by
      rw [re]
      exact cleared_average p q r h K L (na*nc) s sign phase_norm product_norm

/-- The three norm constraints needed by the signed average follow from
    the original complex coefficients. -/
theorem actual_complex_mean (a b c d g : ℂ) (s : ℝ)
    (sign : s = -1 ∨ s = 1)
    (phase_norm : Complex.normSq g = 1)
    (first : Complex.normSq a + Complex.normSq b = 1)
    (second : Complex.normSq c + Complex.normSq d = 1) :
    let h := g.re
    let r := g.im
    let u := conj g * a * c
    let p := u.re
    let q := u.im
    let K := (b * conj d).re
    let L := Complex.normSq a + Complex.normSq c
    let δ := -L*r + 2*s*q
    let N : ℂ := u * ⟨4*s*h*K,2*r*(Complex.normSq b+Complex.normSq d)⟩ +
      ⟨2*s*(Complex.normSq c*Complex.normSq b+Complex.normSq a*Complex.normSq d),0⟩
    δ ≠ 0 →
      δ * (r - s * ((N / ⟨0,2*δ⟩ - u).im)) =
        L*h^2 - 2*p^2 + 2*h*p*K := by
  dsimp only
  let u := conj g * a * c
  have hg : g.im^2 + g.re^2 = 1 := by
    simpa [Complex.normSq_apply, pow_two, add_comm] using phase_norm
  have hu : u.re^2+u.im^2 = Complex.normSq a * Complex.normSq c := by
    have norm_u : Complex.normSq u = Complex.normSq a * Complex.normSq c := by
      simp [u, Complex.normSq_mul, Complex.normSq_conj, phase_norm]
    simpa [Complex.normSq_apply, pow_two] using norm_u
  have pair : (⟨u.re,u.im⟩ : ℂ) = u := by exact Complex.ext rfl rfl
  have mean := coordinate_cleared_mean u.re u.im g.im g.re (b*conj d).re
    (Complex.normSq a) (Complex.normSq b) (Complex.normSq c) (Complex.normSq d) s
    sign hg first second hu
  dsimp only at mean
  simpa only [pair] using mean

private theorem nonnegative_numerator_real (p h K a b c d : ℝ)
    (rows1 : a+b = 1) (rows2 : c+d = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (angle : p^2 ≤ h^2*(a*c)) (overlap : K^2 ≤ b*d) :
    0 ≤ (a+c)*h^2 - 2*p^2 + 2*h*p*K := by
  let H := a*d+c*b
  have Hnn : 0 ≤ H := add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb)
  have Hsq : 4*(a*c)*(b*d) ≤ H^2 := by
    dsimp [H]
    nlinarith only [sq_nonneg (a*d-c*b)]
  have angle_overlap : p^2*K^2 ≤ h^2*(a*c)*(b*d) := by
    exact mul_le_mul angle overlap (sq_nonneg K) (mul_nonneg (sq_nonneg h) (mul_nonneg ha hc))
  have square : (2*h*p*K)^2 ≤ (h^2*H)^2 := by
    calc
      _ = 4*h^2*(p^2*K^2) := by ring
      _ ≤ 4*h^2*(h^2*(a*c)*(b*d)) := by
        exact mul_le_mul_of_nonneg_left angle_overlap (by positivity)
      _ = h^4*(4*(a*c)*(b*d)) := by ring
      _ ≤ h^4*H^2 := mul_le_mul_of_nonneg_left Hsq (by positivity)
      _ = _ := by ring
  have mixed : -(h^2*H) ≤ 2*h*p*K :=
    (abs_le_of_sq_le_sq' square (mul_nonneg (sq_nonneg h) Hnn)).1
  have Hform : H = a+c-2*(a*c) := by
    have hb' : b = 1-a := by rw [← rows1]; ring
    have hd' : d = 1-c := by rw [← rows2]; ring
    dsimp [H]
    rw [hb',hd']
    ring
  rw [Hform] at mixed
  nlinarith only [mixed,angle]

/-- Actual complex form of the weak phase condition. This proof avoids
    angles and square roots, and includes a*c=0 and Re(g)=0. -/
theorem nonnegative_complex_numerator (a b c d g : ℂ)
    (first : Complex.normSq a + Complex.normSq b = 1)
    (second : Complex.normSq c + Complex.normSq d = 1)
    (angle : (conj g*a*c).re^2 ≤ g.re^2*(Complex.normSq a*Complex.normSq c)) :
    0 ≤ (Complex.normSq a+Complex.normSq c)*g.re^2 -
      2*(conj g*a*c).re^2 +
      2*g.re*(conj g*a*c).re*(b*conj d).re := by
  apply nonnegative_numerator_real _ _ _ _ _ _ _ first second
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) angle
  simpa only [pow_two, Complex.normSq_mul, Complex.normSq_conj] using
    Complex.re_sq_le_normSq (b*conj d)

/-- Choose a real twist sign whose denominator has sign opposite to r. -/
theorem choose_twist (L r q : ℝ) (Lpos : 0 < L) (r_nonzero : r ≠ 0) :
    ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ r * (-L*r + 2*s*q) < 0 := by
  have sqpos : 0 < r^2 := sq_pos_of_ne_zero r_nonzero
  have prodpos : 0 < L*r^2 := mul_pos Lpos sqpos
  by_cases rq : 0 ≤ r*q
  · exact ⟨-1, Or.inl rfl, by nlinarith only [prodpos,rq]⟩
  · exact ⟨1, Or.inr rfl, by nlinarith only [prodpos,lt_of_not_ge rq]⟩

/-- A twist with nonzero denominator and nonpositive excess mean exists
    throughout the weak phase regime, assuming a nonreal phase and L>0. -/
theorem choose_nonpositive_mean (a b c d g : ℂ)
    (phase_norm : Complex.normSq g = 1)
    (first : Complex.normSq a + Complex.normSq b = 1)
    (second : Complex.normSq c + Complex.normSq d = 1)
    (angle : (conj g*a*c).re^2 ≤ g.re^2*(Complex.normSq a*Complex.normSq c))
    (Lpos : 0 < Complex.normSq a + Complex.normSq c) (r_nonzero : g.im ≠ 0) :
    let h := g.re
    let r := g.im
    let u := conj g * a * c
    let L := Complex.normSq a + Complex.normSq c
    ∃ s : ℝ, (s = -1 ∨ s = 1) ∧
      let δ := -L*r + 2*s*u.im
      let N : ℂ := u * ⟨4*s*h*(b*conj d).re,2*r*(Complex.normSq b+Complex.normSq d)⟩ +
        ⟨2*s*(Complex.normSq c*Complex.normSq b+Complex.normSq a*Complex.normSq d),0⟩
      δ ≠ 0 ∧ 4*r*(r - s*((N / ⟨0,2*δ⟩ - u).im)) ≤ 0 := by
  dsimp only
  obtain ⟨s,sign,twist⟩ := choose_twist _ g.im (conj g*a*c).im Lpos r_nonzero
  refine ⟨s,sign,?_⟩
  dsimp only
  constructor
  · exact (mul_ne_zero_iff.mp (ne_of_lt twist)).2
  · let δ := -(Complex.normSq a + Complex.normSq c)*g.im + 2*s*(conj g*a*c).im
    have δ_nonzero : δ ≠ 0 := (mul_ne_zero_iff.mp (ne_of_lt twist)).2
    have mean := actual_complex_mean a b c d g s sign phase_norm first second δ_nonzero
    have X_nonneg := nonnegative_complex_numerator a b c d g first second angle
    apply nonpos_of_mul_nonpos_left (b := -(g.im*δ))
    · calc
        _ = -(4*g.im^2) * ((-(Complex.normSq a + Complex.normSq c)*g.im +
              2*s*(conj g*a*c).im) * (g.im - s * ((_ / ⟨0,2*δ⟩ - conj g*a*c : ℂ).im))) := by
          dsimp [δ]
          ring
        _ = -(4*g.im^2) * _ := congrArg (fun x : ℝ => -(4*g.im^2)*x) mean
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) X_nonneg
    · exact neg_pos.mpr twist

#print axioms choose_nonpositive_mean
#print axioms coordinate_cleared_mean
#print axioms actual_complex_mean
#print axioms nonnegative_complex_numerator
#print axioms choose_twist

end LOCC.ImprimitiveAverage
