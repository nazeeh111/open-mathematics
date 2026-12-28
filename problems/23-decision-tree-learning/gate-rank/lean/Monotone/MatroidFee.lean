import Monotone.Powered

/-! Integer arithmetic for the uniform price comparison. Here k is
    floor(log_2(v/P)). All logarithms in the hypotheses are cleared. -/
namespace CubeTree.MatroidFee

theorem width (m : ℕ) : 2*m+1 ≤ 4*2^(m/2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 4
    · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with e|e|e|e <;> subst m <;> decide
    have prev := ih (m-2) (by omega)
    rw [show m/2 = (m-2)/2+1 by omega,pow_succ]
    omega

theorem radius {d e P v k : ℕ}
    (price : 2^d * P ≤ (2*d+e+1)*v)
    (next : v < 2^(k+1)*P) : d ≤ 2*k+e+5 := by
  have h : 2^d * P < 2^(2+(d+e)/2+(k+1))*P := by
    calc
      _ ≤ (2*d+e+1)*v := price
      _ < (2*d+e+1)*(2^(k+1)*P) := Nat.mul_lt_mul_of_pos_left next (by omega)
      _ ≤ (4*2^((d+e)/2))*(2^(k+1)*P) :=
        Nat.mul_le_mul_right _ ((show 2*d+e+1 ≤ 2*(d+e)+1 by omega).trans (width _))
      _ = _ := by rw [pow_add _ (2+(d+e)/2),pow_add _ 2]; ring
  have lt : d < 2+(d+e)/2+(k+1) := by
    by_contra bad
    exact Nat.not_le_of_gt h (Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt bad)))
  omega

theorem unexpected {t b d e k P v : ℕ}
    (radiusBound : d ≤ 2*k+e+5)
    (forced : 2^b*P ≤ 2^(2*d+e+1)*v)
    (next : v < 2^(k+1)*P)
    (plan : t ≤ b+2*d+e+1) : t ≤ 9*k+6*e+22 := by
  have h : 2^b * P < 2^(2*d+e+1+(k+1))*P := by
    rw [pow_add _ (2*d+e+1),mul_assoc]
    exact forced.trans_lt (Nat.mul_lt_mul_of_pos_left next (Nat.pow_pos (by decide)))
  have less : b < 2*d+e+1+(k+1) := by
    by_contra bad
    exact Nat.not_le_of_gt h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt bad)))
  omega

set_option exponentiation.threshold 320 in
theorem compose {P v k e t a : ℕ}
    (low : 2^k*P ≤ v) (toll : t ≤ 9*k+6*e+22)
    (paid : 2^(a+128*e) ≤ P^288) (gap : 1 ≤ k ∨ 2 ≤ e) :
    2^(a+t+192) ≤ v^288 := by
  calc
    _ ≤ 2^(k*288+(a+128*e)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^k)^288*2^(a+128*e) := by rw [pow_add, pow_mul]
    _ ≤ (2^k)^288*P^288 := Nat.mul_le_mul_left _ paid
    _ = (2^k*P)^288 := (mul_pow _ _ _).symm
    _ ≤ v^288 := Nat.pow_le_pow_left low _

theorem one_child {u w a t : ℕ} (toll : t ≤ 28)
    (paid : 2^(a+192) ≤ u^32) (twice : 2*u ≤ w) :
    2^(a+t+192) ≤ w^32 :=
  Powered.large (L:=32) (t:=t) (k:=a) (by omega) paid twice

end CubeTree.MatroidFee
