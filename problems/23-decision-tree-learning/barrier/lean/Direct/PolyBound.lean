import Direct.PolyJoint

/-! Balancing the two estimates. The exponent of the list length in
the total cost is at most d + 2. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

/-- A constant depending only on the degree. -/
def degreeFee (d : ℕ) : ℝ :=
  768 * (d : ℝ) * (d + 1) + max 192 (384 * (d : ℝ)^2 * 4608^d)

theorem expense_bound {d D : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D) :
    expense d D ((D : ℝ)^(d-1)) ≤ degreeFee d * (D : ℝ)^(d+1) := by
  let x : ℝ := D
  have hx : 1 ≤ x := by unfold x; exact_mod_cast hD
  have h : 0 < x := zero_lt_one.trans_le hx
  have ht : 1 ≤ x^(d-1) := one_le_pow₀ hx
  have e : x^2 * x^(d-1) = x^(d+1) := by rw [← pow_add, show 2+(d-1) = d+1 by omega]
  have e' : (x^2)^d = x^(d+1) * x^(d-1) := by
    rw [← pow_mul, ← pow_add, show 2*d = d+1+(d-1) by omega]
  have div : 4 * (24 * (192 * x^2))^d / x^(d-1) = 4 * 4608^d * x^(d+1) := by
    rw [div_eq_iff (pow_pos h _).ne', ← mul_assoc (24 : ℝ), mul_pow, e']
    norm_num
    ring
  have mono : x^2 ≤ x^(d+1) := by
    rw [← e]
    exact le_mul_of_one_le_right (sq_nonneg x) ht
  have first : 4 * (d : ℝ) * (d+1) * (192 * x^2) ≤
      768 * (d : ℝ) * (d+1) * x^(d+1) := by
    rw [show 4 * (d : ℝ) * (d+1) * (192 * x^2) = 768 * (d : ℝ) * (d+1) * x^2 by ring]
    exact mul_le_mul_of_nonneg_left mono
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
        (add_nonneg (Nat.cast_nonneg d) zero_le_one))
  have low : 96 * x^2 * (x^(d-1)+1) ≤ 192 * x^(d+1) := by
    rw [mul_add, mul_one, mul_assoc, e]
    linarith
  have high : 96 * (d : ℝ)^2 * (4 * (24 * (192 * x^2))^d / x^(d-1)) =
      384 * (d : ℝ)^2 * 4608^d * x^(d+1) := by rw [div]; ring
  unfold degreeFee
  rw [add_mul]
  refine add_le_add first (max_le (low.trans ?_) (le_trans (le_of_eq high) ?_))
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos h _).le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos h _).le

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  {P : J → (I → Bool) → ℝ} {d : ℕ}

/-- Every face has a product maximizer with this simultaneous certificate.
In particular changes of arbitrary size are covered. -/
theorem fixed_list (hd : 1 ≤ d) (hp : ∀ j, DegreeLE d (P j))
    (nz : ∀ j z, P j z ≠ 0) (S : Finset I) (v : I → Bool) :
    ∃ x : I → Bool, (∀ i ∈ S, x i = v i) ∧
      (∀ z, (∀ i ∈ S, z i = v i) → |∏ j, P j z| ≤ |∏ j, P j x|) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ degreeFee d * (d : ℝ)^(d+1) * (Fintype.card J : ℝ)^(d+2) ∧
      ∀ z, (∀ i ∈ S, z i = v i) → signs P z ≠ signs P x →
        1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i := by
  let t := Fintype.card J
  have hD : 1 ≤ t * d := Nat.mul_pos Fintype.card_pos hd
  have h : (0 : ℝ) < ((t*d : ℕ) : ℝ) := by exact_mod_cast (show 0 < t*d from hD)
  obtain ⟨x, hx, peak, w, hw, cost, changed⟩ :=
    simultaneous hd hp nz S v (pow_pos h (d-1))
  refine ⟨x, hx, peak, w, hw, cost.trans ?_, changed⟩
  refine (mul_le_mul_of_nonneg_left (expense_bound hd hD) (Nat.cast_nonneg t)).trans_eq ?_
  unfold t
  rw [Nat.cast_mul, mul_pow, pow_succ (Fintype.card J : ℝ) (d+1)]
  ring

end Direct.PolySign
