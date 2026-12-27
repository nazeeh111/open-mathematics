import Direct.CutScreen

/-! Numerical horizons for rank search at dyadic precision. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

/-- The output-depth profile pays for the entire boundary. -/
theorem cutoff_nums {r l d : ℕ} (hd : d = 3*(r+l)) :
    2^l * profile d r ≤ 2^d := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from by positivity)
  calc
    _ = 2^l * (2^d * profile d r) := by ring
    _ ≤ 2^l * (2^r * 3^d) := Nat.mul_le_mul_left _ (survival _ _)
    _ = 54^(r+l) := by
      rw [hd,pow_mul (3:ℕ), show 54 = (2:ℕ)*3^3 from by decide, mul_pow,pow_add]
      ring
    _ ≤ 64^(r+l) := Nat.pow_le_pow_left (by decide) _
    _ = 2^d * 2^d := by
      rw [hd,show (64:ℕ) = 2^3*2^3 from by decide,mul_pow,pow_mul]

theorem scale_gap {r l d T : ℕ} (hd : d = 3*(r+l)) (ht : T = 32*d) (pos : 0 < d) :
    32 * 2^d * 2^l * 64^r * 81^T < 128^T := by
  have h : 32 * 2^d * 2^l * 64^r < 2^(16*d) := by
    rw [show (32:ℕ) = 2^5 from by decide,show (64:ℕ) = 2^6 from by decide,
        ← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  calc
    _ < 2^(16*d) * 81^T := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = (2*81^2)^(16*d) := by rw [mul_pow,← pow_mul,show 2*(16*d) = T by omega]
    _ ≤ (128^2)^(16*d) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul,show 2*(16*d) = T by omega]

theorem tail_nums {r l d T : ℕ} (hd : d = 3*(r+l)) (ht : T = 32*d) (pos : 0 < d) :
    32 * 2^d * 2^l * (profile T r)^2 < 2^T := by
  have w := Nat.pow_le_pow_left (support_bound T r) 2
  have u : 64^T * (profile T r)^2 ≤ 64^r * 81^T := by
    rw [mul_pow, mul_pow, ← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm T 2,Nat.mul_comm r 2,pow_mul,pow_mul,pow_mul] at w
    exact w
  suffices g : 64^T * (32 * 2^d * 2^l * (profile T r)^2) < 64^T * 2^T from
    Nat.lt_of_mul_lt_mul_left g
  calc
    _ = 32 * 2^d * 2^l * (64^T * (profile T r)^2) := by ring
    _ ≤ 32 * 2^d * 2^l * (64^r * 81^T) := Nat.mul_le_mul_left _ u
    _ < 64^T * 2^T := by
      rw [← Nat.mul_assoc,← mul_pow]
      exact scale_gap hd ht pos

theorem tail_small {m k n q G J K : ℕ} (gap : 32*G*K*m^2 < J)
    (hq : 0 < q) (unit : 32*G*K*m*q = k*n) : k * (m*n) < J*q := by
  calc
    _ = m*(k*n) := by ring
    _ = (32*G*K*m^2)*q := by rw [←unit]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gap hq

theorem loss_nums {P E K e N k a : ℕ}
    (out : E*e ≤ P*(E*(3*a/k)+N)) (head : K*P ≤ E)
    (p : 0 < k) (g : 0 < E) (unit : 4*E*K*a = k*N) (l : 0 < K) :
    K*e ≤ 2*N := by
  have q : E*(3*a/k) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = E*((3*a/k)*k) := by ring
      _ ≤ E*(3*a) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ 4*E*K*a := by
        have := Nat.mul_le_mul_right (E*a) (show 3 ≤ 4*K by omega)
        calc
          _ = 3 * (E*a) := by ring
          _ ≤ 4*K*(E*a) := this
          _ = _ := by ring
      _ = k*N := unit
  apply Nat.le_of_mul_le_mul_left _ g
  calc
    _ = K*(E*e) := by ring
    _ ≤ K*(P*(E*(3*a/k)+N)) := Nat.mul_le_mul_left _ out
    _ = K*P*(E*(3*a/k)+N) := by ring
    _ ≤ E*(N+N) := Nat.mul_le_mul head (Nat.add_le_add_right q _)
    _ = E*(2*N) := by ring

end Direct.Cut
