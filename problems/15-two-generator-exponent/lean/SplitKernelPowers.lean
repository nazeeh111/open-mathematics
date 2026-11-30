import HallCollection

namespace SplitKernelPowers

open HallCollection

variable {G : Type*} [Group G]

/-- Expansion in the ambient group; a split complement element of order
dividing four contributes the identity as the final factor. -/
theorem fourth_power (m g : G) :
    (m*g)^4 = m * MulAut.conj g m * MulAut.conj (g^2) m *
      MulAut.conj (g^3) m * g^4 := by
  simp [MulAut.conj_apply, pow_succ, mul_assoc]

theorem fourth_power_involution (m g : G) (hg : g^2 = 1) :
    (m*g)^4 = (m * MulAut.conj g m)^2 := by
  have hsq : (m*g)^2 = m * MulAut.conj g m := by
    have h : (m*g)^2 = m * MulAut.conj g m * g^2 := by
      simp [MulAut.conj_apply, pow_two, mul_assoc]
    simpa [hg] using h
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hsq]

private theorem bracket_one {x y : G} (h : Commute x y) : bracket x y = 1 := by
  simp [bracket, mul_assoc, h.eq]

private theorem central_power (x y : G) (n : ℕ)
    (central : ∀ z, Commute (bracket y x) z) :
    (x*y)^n = x^n * y^n * (bracket y x)^(n.choose 2) := by
  have hx := bracket_one (central x)
  have hy := bracket_one (central y)
  simpa [hx, hy] using hall_power x y (by simp [hx]) (by simp [hx])
    (by simp [hy]) (by simp [hy]) n

theorem bracket_square (x y : G) (four : ∀ z : G, z^4 = 1)
    (central : ∀ z, Commute (bracket x y) z) : (bracket x y)^2 = 1 := by
  have h₆ := central_power y x 4 central
  rw [four, four, four] at h₆
  have e : (bracket x y)^6 = 1 := by simpa using h₆.symm
  calc
    _ = (bracket x y)^4 * (bracket x y)^2 := by rw [four, one_mul]
    _ = (bracket x y)^6 := (pow_add _ 4 2).symm
    _ = 1 := e

theorem square_central (x y : G) (four : ∀ z : G, z^4 = 1)
    (central : ∀ z, Commute (bracket x y) z) : Commute (x^2) y := by
  have conjx : MulAut.conj y⁻¹ x = x * bracket x y := by simp [bracket, mul_assoc]
  have fixed : MulAut.conj y⁻¹ (x^2) = x^2 := by
    rw [map_pow, conjx, (central x).symm.mul_pow, bracket_square x y four central, mul_one]
  calc
    x^2 * y = y * MulAut.conj y⁻¹ (x^2) := by simp [mul_assoc]
    _ = y * x^2 := by rw [fixed]

/-- Polarization at representatives, with the right commutator convention
of HallCollection. Since the commutator is an involution, its two
orientations have the same value. -/
theorem square_polarization (x y : G) (four : ∀ z : G, z^4 = 1)
    (central : ∀ a b z : G, Commute (bracket a b) z) :
    (x*y)^2 = x^2 * y^2 * bracket x y := by
  have invc : (bracket x y)⁻¹ = bracket y x := by simp [bracket, mul_inv_rev, mul_assoc]
  have self : (bracket x y)⁻¹ = bracket x y := by
    apply inv_eq_of_mul_eq_one_right
    simpa [pow_two] using bracket_square x y four (central x y)
  rw [central_power x y 2 (central y x), ← invc, self]
  simp

private theorem cross (b a t : G) (central : Commute (bracket b a) t) :
    b * (a*t) = a * (b * (t * bracket b a)) := by
  rw [← central.eq]
  simp [bracket, mul_assoc]

/-- Polarizing a four-factor norm word in a class-two kernel produces one
central commutator per crossing. Substitute the four consecutive conjugates
of x for the a's and those of y for the b's. -/
theorem four_factor_polarization (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : G)
    (central : ∀ a b z : G, Commute (bracket a b) z) :
    (a₀*b₀)*(a₁*b₁)*(a₂*b₂)*(a₃*b₃) =
    (a₀*a₁*a₂*a₃)*(b₀*b₁*b₂*b₃) *
      (bracket b₂ a₃ * bracket b₁ a₂ * bracket b₁ a₃ *
       bracket b₀ a₁ * bracket b₀ a₂ * bracket b₀ a₃) := by
  simp only [mul_assoc]
  rw [cross b₂ a₃ _ (central _ _ _)]
  try simp only [mul_assoc]
  rw [cross b₁ a₂ _ (central _ _ _)]
  try simp only [mul_assoc]
  rw [cross b₁ a₃ _ (central _ _ _)]
  try simp only [mul_assoc]
  rw [cross b₀ a₁ _ (central _ _ _)]
  try simp only [mul_assoc]
  rw [cross b₀ a₂ _ (central _ _ _)]
  try simp only [mul_assoc]
  rw [cross b₀ a₃ _ (central _ _ _)]
  try simp only [mul_assoc]

#print axioms four_factor_polarization
#print axioms fourth_power
#print axioms fourth_power_involution
#print axioms bracket_square
#print axioms square_central
#print axioms square_polarization
end SplitKernelPowers
