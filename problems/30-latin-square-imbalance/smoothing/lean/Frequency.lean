import Equality
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp

/-!
Arithmetic of the two Fourier series in the first variation.
The signed denominator is nonzero and can have either sign. The
trigonometric and prime sum estimates are separate from this file.
-/

namespace Balance.Smoothing
noncomputable section

structure Index where
  u : ℤ
  v : ℤ
  lt : |v| < u
  nz : v ≠ 0
  cop : u.natAbs.Coprime v.natAbs

namespace Index
variable (x y : Index)

def s := x.u + x.v
def d := x.u - x.v

lemma pos : 0 < x.u := lt_of_le_of_lt (abs_nonneg _) x.lt

lemma s_pos : 0 < x.s := by
  have := (abs_lt.mp x.lt).1
  unfold s
  omega

lemma d_pos : 0 < x.d := by
  have := (abs_lt.mp x.lt).2
  unfold d
  omega

lemma ne : x.s ≠ x.d := by
  have := x.nz
  unfold s d
  omega

lemma primitive (h : x.u * y.v = y.u * x.v) : x = y := by
  have e := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at e
  have h₁ : x.u.natAbs ∣ y.u.natAbs := by
    apply x.cop.dvd_of_dvd_mul_right
    rw [← e]
    exact dvd_mul_right _ _
  have h₂ : y.u.natAbs ∣ x.u.natAbs := by
    apply y.cop.dvd_of_dvd_mul_right
    rw [e]
    exact dvd_mul_right _ _
  have he := Nat.dvd_antisymm h₁ h₂
  have hx := x.pos
  have hy := y.pos
  have hu : x.u = y.u := by omega
  rw [← hu] at h
  have hv := mul_left_cancel₀ (ne_of_gt hx) h
  cases x
  cases y
  simp_all only [Index.mk.injEq, and_self, eq_self_iff_true, true_and, and_true, eq_comm]

lemma resonance : x.s * y.d = y.s * x.d ↔ x = y := by
  constructor
  · intro eqn
    apply x.primitive y
    unfold s d at eqn
    linarith
  · rintro rfl
    rfl

lemma no_diagonal : x.d * y.d ≠ y.s * x.d := by
  intro h
  apply y.ne
  rw [mul_comm x.d] at h
  exact (mul_right_cancel₀ (ne_of_gt x.d_pos) h).symm

theorem zero_mode {j₀ t b : ℤ} (hp : 0 < j₀) (hx : x.s = j₀ * t)
    (hy : y.s = j₀ * b) : t * y.d - b * x.d = 0 ↔ x = y := by
  rw [← x.resonance y, hx, hy, mul_assoc, mul_assoc, sub_eq_zero]
  exact (mul_right_inj' (ne_of_gt hp)).symm

lemma affine_mode {j₀ t b : ℤ} (hx : x.s = j₀ * t) (hy : y.s = j₀ * b)
    (sign : ℤ) : t * y.d + sign * (b * x.d) =
        (y.d + sign * y.s) * t - sign * 2 * b * x.v := by
  have hd : x.d = x.s - 2 * x.v := by unfold d s; ring
  rw [hd, hx, hy]
  ring

end Index

/-- The small and large parts of a series index force the corresponding
divisibility conditions without canceling a common nonunit. -/
theorem factors {j t s r : ℕ} (h₁ : j.Coprime r) (h₂ : t.Coprime s) :
    j*t ∣ s*r ↔ j ∣ s ∧ t ∣ r := by
  constructor
  · intro h
    exact ⟨h₁.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) h),
      h₂.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) h)⟩
  · rintro ⟨a,b⟩
    exact mul_dvd_mul a b

lemma coefficient {d Z π k : ℝ} (hd : d ≠ 0) (hz : Z ≠ 0) (hp : π ≠ 0) :
    -(2 * π * k / (d * Z)) / π * (Z/2) = -k/d := by
  field_simp
  ring

/-- Exact cancellation of the main term, including an arbitrary prescribed
value. The remaining quantities are the two series errors. -/
theorem main_term {u v d K γ S T : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : d ≠ 0) :
    2 * K / (u*v) + 2*d/(u*v) * (-(K-u*v*γ/2)/d + S - T) - γ =
      2*d/(u*v) * (S-T) := by
  field_simp
  ring

theorem bounded_scale {u v : ℝ} (h : |v| < u) (h' : 1 ≤ |v|) :
    |2*(u-v)/(u*v)| ≤ 4 := by
  have hu : 0 < u := lt_of_le_of_lt (abs_nonneg _) h
  have hv := (abs_lt.mp h).2
  have hd := (abs_lt.mp h).1
  rw [abs_div, abs_mul u, abs_of_pos hu, abs_of_pos (show 0 < 2*(u-v) by linarith)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end
end Balance.Smoothing
