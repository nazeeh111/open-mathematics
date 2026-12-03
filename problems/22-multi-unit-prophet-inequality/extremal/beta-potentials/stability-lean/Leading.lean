import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Prophet58.Stability

def error (k : ℕ) (x a : ℝ) : ℝ :=
  x ^ (k + 1) - (k + 1 : ℕ) * a ^ k * x + k * a ^ (k + 1)

theorem error_succ (k : ℕ) (x a : ℝ) :
    error (k + 1) x a = x * error k x a + (k + 1 : ℕ) * a ^ k * (x - a)^2 := by
  simp only [error, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem error_at_center (k : ℕ) (a : ℝ) : error k a a = 0 := by
  simp only [error, Nat.cast_add, Nat.cast_one, pow_succ a k]
  ring

theorem error_nonnegative (k : ℕ) (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ error k x a := by
  induction k with
  | zero => simp [error]
  | succ k ih =>
    rw [error_succ]
    exact add_nonneg (mul_nonneg hx ih)
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ha.le _)) (sq_nonneg _))

theorem error_eq_zero_iff (k : ℕ) (x a : ℝ)
    (hk : 1 ≤ k) (hx : 0 ≤ x) (ha : 0 < a) :
    error k x a = 0 ↔ x = a := by
  constructor
  · intro h
    cases k with
    | zero => omega
    | succ k =>
      by_contra hne
      have hsq : 0 < (x - a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hc : 0 < ((k + 1 : ℕ) : ℝ) * a ^ k :=
        mul_pos (by positivity) (pow_pos ha _)
      have hp := add_pos_of_nonneg_of_pos
        (mul_nonneg hx (error_nonnegative k x a hx ha)) (mul_pos hc hsq)
      rw [error_succ] at h
      linarith
  · rintro rfl
    exact error_at_center k _

/-- The candidate a is the unique maximizer of the scalar gain over x ≥ 0. -/
theorem exact_gain_maximum (k : ℕ) (s η β a x : ℝ)
    (hk : 1 ≤ k) (hx : 0 ≤ x) (ha : 0 < a) (hβ : 0 < β)
    (hslope : s * η = (k + 1 : ℕ) * β * a ^ k) :
    s * η * x - β * x ^ (k + 1) ≤ k * β * a ^ (k + 1) ∧
      (s * η * x - β * x ^ (k + 1) = k * β * a ^ (k + 1) ↔ x = a) := by
  have hdiff :
      k * β * a ^ (k + 1) - (s * η * x - β * x ^ (k + 1)) =
        β * error k x a := by
    rw [hslope]
    unfold error
    ring
  constructor
  · exact sub_nonneg.mp (hdiff.symm ▸ mul_nonneg hβ.le (error_nonnegative k x a hx ha))
  · constructor
    · intro he
      rw [he, sub_self] at hdiff
      exact (error_eq_zero_iff k x a hk hx ha).mp
        ((mul_eq_zero.mp hdiff.symm).resolve_left hβ.ne')
    · rintro rfl
      rw [error_at_center, mul_zero] at hdiff
      exact (sub_eq_zero.mp hdiff).symm

#print axioms error_succ
#print axioms error_nonnegative
#print axioms error_eq_zero_iff
#print axioms exact_gain_maximum

end Prophet58.Stability
