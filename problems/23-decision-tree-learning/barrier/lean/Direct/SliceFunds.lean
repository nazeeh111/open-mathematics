import Direct.TollOuter

/-! Clearing a common denominator in the weighted fractional-cover estimate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {I : Type} [DecidableEq I] {n d : ℕ}

omit [DecidableEq I] in
theorem power_bound (q : 1 ≤ d) (a : I → ℕ) (F : Finset I) :
    ∑ j ∈ F, (a j)^d ≤ (∑ j ∈ F, a j)^d := by
  obtain ⟨e,h⟩ := Nat.exists_eq_add_of_le q
  rw [h,pow_add,pow_one,mul_comm,mul_sum]
  exact sum_le_sum (fun i m => by
    rw [pow_add,pow_one,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) m) _))

theorem funded {D h c q m b : ℕ}
    (fee : 2^h ≤ c^9)
    (cover : b ≤ 2*D*(16*m)^q) :
    2^(q*h)*b ≤ 2*D*((16*m*c)^(9*q)) := by
  rw [Nat.mul_comm q h, pow_mul]
  calc
    _ ≤ (c^9)^q * (2*D*((16*m)^9)^q) := by
      refine Nat.mul_le_mul (Nat.pow_le_pow_left fee _) (cover.trans ?_)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_self_pow
        (by decide : (9:ℕ) ≠ 0) _) _)
    _ = _ := by rw [mul_left_comm, ← mul_pow, ← mul_pow, mul_comm c, pow_mul]

omit [DecidableEq I] in
theorem aggregate {F : Finset I} {D l q : ℕ} {a h b : I → ℕ}
    (p : 1 ≤ q)
    (unit : ∀ i ∈ F, 2^(q*h i)*b i ≤ 2*D*(a i)^(9*q))
    (cap : ∑ i ∈ F, a i ≤ l) :
    (∑ i ∈ F, 2^(q*h i)*b i) ≤ D*(2*l)^(9*q) := by
  refine (sum_le_sum unit).trans ?_
  rw [← mul_sum, mul_pow 2, ← mul_assoc, mul_comm D]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
    ((power_bound (by omega) a F).trans (Nat.pow_le_pow_left cap _))

end Direct.Slice
