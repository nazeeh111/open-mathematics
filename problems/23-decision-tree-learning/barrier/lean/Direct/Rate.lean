import Direct.Length

/-!
A fourth-root range of aggregate polynomial exponents. The coefficient
is deliberately explicit and small after taking the reciprocal. The
clock comparison makes no assumption about satisfiability.
-/

namespace Direct.Chain

def factor (T : ℕ) : ℕ := 8*(T+1)^4 + 2^28

/-- Let j be the iterated integer logarithm of the learning dimension.
An aggregate budget (n L)^d fits strictly below the SAT rate whenever
factor(T) * d^4 ≤ j. The same exponent fits the output truncation. -/
theorem range_bound {n L T d : ℕ} (r : ℕ)
    (pos : 0 < L) (hn : ∃ b : ℕ, n = 2^b)
    (clock : Nat.log 2 n * Nat.log 2 L ≤ T * L)
    (large : T+5 ≤ Nat.log 2 L)
    (fits : factor T * d^4 ≤ Nat.log 2 (Nat.log 2 n)) :
    d ≤ leafExponent r n ∧ Below L n d := by
  have logn : Nat.log 2 n ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.log 2 L by omega)
    exact clock.trans ((Nat.mul_comm T L).le.trans (Nat.mul_le_mul_left _ (by omega)))
  have bound := fits.trans (Nat.log_mono_right (b := 2) logn)
  by_cases z : d = 0
  · subst d
    refine ⟨Nat.zero_le _,0,?_ ,?_⟩
    · simp
    · simpa using (Nat.pow_pos pos : 0 < L^4)
  have hd : 0 < d := Nat.pos_of_ne_zero z
  constructor
  · have enough : 2^28*d ≤ Nat.log 2 (Nat.log 2 n) := by
      apply LE.le.trans _ fits
      exact Nat.mul_le_mul (Nat.le_add_left _ _)
        (by simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 4))
    have short := (Nat.le_div_iff_mul_le (by decide : 0 < 2^28)).mpr
      (show d*2^28 ≤ Nat.log 2 (Nat.log 2 n) from (Nat.mul_comm _ _).le.trans enough)
    exact short.trans (Nat.le_add_left _ _)
  · apply price pos hn clock (by omega)
    rw [mul_pow, ← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (show 8*(T+1)^4 < factor T from
        Nat.lt_add_of_pos_right (by decide : 0 < 2^28)) (Nat.pow_pos hd)) bound

/-- In particular the condition on d eventually includes any
prescribed fixed power, even using only the lower bound L ≤ n. -/
theorem fits_eventually (T d : ℕ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ n ≥ L,
      factor T * d^4 ≤ Nat.log 2 (Nat.log 2 n) := by
  refine ⟨2^(2^(factor T * d^4)),fun _ high _ room => ?_⟩
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide)
    (high.trans room))

end Direct.Chain
