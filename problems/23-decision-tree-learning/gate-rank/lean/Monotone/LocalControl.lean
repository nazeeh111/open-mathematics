import Monotone.MatroidFee
import Mathlib.Tactic.Linarith

/-! Extra unmarked controls that reappear among the nonchains
subtract a full unit from the logarithmic allowance. -/
namespace CubeTree.MatroidFee

theorem shrink {e f k j : ℕ} (sub : e ≤ f)
    {P T v : ℕ} (price : 2^(f-e)*P ≤ T)
    (low : 2^j*T ≤ v) (next : v < 2^(k+1)*P) :
    f+j ≤ e+k := by
  have h : 2^(j+(f-e))*P < 2^(k+1)*P := by
    rw [pow_add, mul_assoc]
    exact ((Nat.mul_le_mul_left _ price).trans low).trans_lt next
  by_contra bad
  exact Nat.not_le_of_gt h (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem extra_slots {k j e m t : ℕ} (drop : j+m ≤ k)
    (paid : t ≤ 9*j+6*(e+m)+22) : t ≤ 9*k+6*e+22 := by omega

theorem overhead {a k e c t : ℕ} (cost : c ≤ a*(1+e+k))
    (trial : t ≤ 9*k+6*e+22) (gap : 1 ≤ k ∨ 2 ≤ e) :
    t+c+1+6*(32+2*a) ≤ k*(9*(32+2*a)) + 4*(32+2*a)*e := by
  rcases gap with h|h
  · nlinarith [Nat.mul_le_mul_left a h, Nat.zero_le (a*e)]
  · nlinarith [Nat.mul_le_mul_left a h, Nat.zero_le (a*k)]

theorem local_bound {a k e c t b P v : ℕ}
    (cost : c ≤ a*(1+e+k)) (trial : t ≤ 9*k+6*e+22)
    (gap : 1 ≤ k ∨ 2 ≤ e) (low : 2^k*P ≤ v)
    (children : 2^(b+4*(32+2*a)*e) ≤ P^(9*(32+2*a))) :
    2^(b+t+c+1+6*(32+2*a)) ≤ v^(9*(32+2*a)) := by
  have h := overhead cost trial gap
  calc
    _ ≤ 2^(k*(9*(32+2*a))+(b+4*(32+2*a)*e)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^k)^(9*(32+2*a))*2^(b+4*(32+2*a)*e) := by rw [pow_add,pow_mul]
    _ ≤ (2^k)^(9*(32+2*a))*P^(9*(32+2*a)) := Nat.mul_le_mul_left _ children
    _ = (2^k*P)^(9*(32+2*a)) := (mul_pow _ _ _).symm
    _ ≤ v^(9*(32+2*a)) := Nat.pow_le_pow_left low _

theorem dominant {a t c b u w : ℕ} (cap : c ≤ a*2) (toll : t ≤ 28)
    (child : 2^(b+6*(32+2*a)) ≤ u^(32+2*a)) (gain : 2*u ≤ w) :
    2^(b+(t+c)+6*(32+2*a)) ≤ w^(32+2*a) :=
  Powered.large (k:=b) (t:=t+c) (L:=32+2*a) (by omega) child gain

end CubeTree.MatroidFee
