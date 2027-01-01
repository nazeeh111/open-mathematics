import Direct.FitSearchBound
import Mathlib.Tactic.FieldSimp

/-!
# Numerical parameters

One fit is asked to reduce minority error by a factor two to the t.
The parameter H is the sum of the size and accuracy lengths.
-/

namespace Direct.Fit

def plan (s L u t : ℕ) : Plan :=
  let h := L+u+12
  let β := 1 / (2:ℚ)^t
  ⟨s, h, 1 / 2^(u+5), β, β / (256*s), β / (32*h)⟩

def tol (p : Plan) := p.α * min p.c p.τ / 64

def bias (p : Plan) := tol p / (2*(p.s:ℚ)^2)

def passes (u t : ℕ) := (u-1)/t + 1

variable {s L u t : ℕ} {ε : ℚ}

/-- The choice of the two cutoffs keeps the comparison error below
the desired fraction of the minority probability plus the floor. -/
theorem plan_valid (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (ht : 1 ≤ t) (u : ℕ) :
    Valid (plan s L u t) (tol (plan s L u t)) := by
  have spos : 1 ≤ (s:ℚ) := by exact_mod_cast hs
  have hp : 1 ≤ ((L+u+12:ℕ):ℚ) := Nat.one_le_cast.mpr (by omega)
  have le : (2:ℚ) ≤ 2^t := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ht)
  have half : 1 / (2:ℚ)^t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) le
  have pos : 0 < (s:ℚ) := by linarith only [spos]
  have height : 0 < ((L+u+12:ℕ):ℚ) := by linarith only [hp]

  have tail : (s:ℚ) / 2^(L+u+12) ≤ 1 / 2^(u+5) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have same : (1:ℚ) / 2^(u+5) / 4 * 2^(L+u+12) = 32 * 2^L := by
      rw [pow_add (2:ℚ) (L+u) 12,pow_add (2:ℚ) L u,pow_add (2:ℚ) u 5]
      field_simp
      ring
    rw [same]
    linarith only [hl,spos]
  have a : 0 < (plan s L u t).α := by simp only [plan]; positivity
  refine ⟨hs, by simp only [plan]; omega, a, ?_, half, ?_, ?_, ?_, ?_, tail, ?_, ?_, ?_, ?_⟩
  · simp only [plan]
    positivity
  · simp only [plan]
    positivity
  · simp only [plan]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp,half]
  · simp only [plan]
    positivity
  · simp only [plan]
    rw [div_le_iff₀ (by positivity)]
    linarith only [spos,half]
  · simp only [plan]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_pos height (one_div_pos.mpr (pow_pos (by norm_num : (0:ℚ) < 2) t))]
  · simp only [plan]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_pos pos (one_div_pos.mpr (pow_pos (by norm_num : (0:ℚ) < 2) t))]
  · let p := plan s L u t
    unfold tol
    linarith only [mul_le_mul_of_nonneg_left (min_le_left p.c p.τ) a.le]
  · let p := plan s L u t
    unfold tol
    linarith only [mul_le_mul_of_nonneg_left (min_le_right p.c p.τ) a.le]

theorem goal_error (s L : ℕ) (hu : 2 ≤ ε * 2^u) (ht : 1 ≤ t) :
    (plan s L u t).β ^ passes u t + 2 * (plan s L u t).α ≤ ε := by
  have cover : u ≤ t * passes u t := by
    have lt : u-1 < ((u-1)/t+1)*t :=
      (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
    rw [passes,Nat.mul_comm]
    omega
  have exp : (1 / (2:ℚ)^t) ^ passes u t ≤ 1 / (2:ℚ)^u := by
    rw [one_div, inv_pow, ← pow_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) cover)
  have target : 2 / (2:ℚ)^u ≤ ε := (div_le_iff₀ (by positivity)).mpr hu
  simp only [plan]
  rw [pow_add (2:ℚ) u 5]
  apply le_trans (add_le_add exp le_rfl)
  apply le_trans _ target
  have eq : (1:ℚ) / (2^u * 2^5) = 1/32 / 2^u := by field_simp; ring
  rw [eq, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem bias_valid {p : Plan} (v : Valid p (tol p)) :
    0 < bias p ∧ (p.s:ℚ)^2 * bias p ≤ tol p := by
  have sp : 0 < (p.s : ℚ) := Nat.cast_pos.mpr v.leaves
  have pos : 0 < tol p := div_pos (mul_pos v.floor (lt_min v.use v.keep)) (by norm_num)
  refine ⟨div_pos pos (by positivity),?_⟩
  rw [bias, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_pos (pow_pos sp 2) pos]

end Direct.Fit
