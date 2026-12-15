import Direct.Budgets
import Direct.Schedule

/-! Size of the explicit finite data and the elementary exponent
comparison behind the length hypothesis. These count mathematical
objects. They are not a Turing machine cost model. -/

namespace Direct.Numeric
open Direct

set_option maxHeartbeats 1400000

structure Sizes (m : ℕ) (s : Parameters) : Prop where
  variablesFit : m ≤ s.n
  encoded : s.N ≤ s.n
  positions : s.g*s.H ≤ s.n
  table : 2^s.H*s.len ≤ s.n
  bitPatterns : 2^(s.z*s.H+3*s.z) ≤ s.n
  centerTrials : 2^s.j ≤ s.n
  elements : ∀ c ≤ (2*m)^3, s.names c ≤ s.n

theorem schedule_sizes {m u A L H : ℕ} (hu : 1024 ≤ u) (form : H = 2^(256*u))
    (lo : 256*u ≤ A) (hi : A ≤ 2*(256*u)) (div : A*L = H) (fit : m ≤ capacity u) :
    Sizes m (config u H A L) := by
  let s := config u H A L
  have atSize : ∀ c ≤ (2*m)^3, s.Margins c := by
    intro c h
    apply margins hu form lo hi div
    rw [form]
    exact clause_bound hu fit h
  have large : 65536 ≤ H := by
    rw [form,show (65536:ℕ) = 2^16 by decide]; exact absorb (by omega)
  have hp : 0 < H := by omega
  have grow := large_pow large (by decide : (1:ℕ) < 11)
  rw [pow_one] at grow
  have lim : 2^(2*H^11) ≤ s.n := by
    have h := (atSize 0 (Nat.zero_le _)).precision
    change 4*2^(2*H^11) < s.n at h
    omega
  have poly : H^34 ≤ s.n := by
    apply (log_bound H 34).trans
    apply LE.le.trans _ lim
    exact absorb (by omega)
  have high := (Nat.pow_le_pow_right hp (by decide : (33:ℕ) ≤ 34)).trans poly
  have nbound : s.N ≤ H^33 := by
    change 16*A*H^32 ≤ _
    have h := power_room hu rfl form
    exact (Nat.mul_le_mul_right (H^32) (by omega : 16*A ≤ H)).trans_eq (by ring)
  have size : 2^(H^5) ≤ s.n := (absorb ((Nat.pow_le_pow_right hp (by decide : (5:ℕ) ≤ 11)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans lim
  refine ⟨?_,nbound.trans high,?_,?_,?_,?_,?_⟩
  · have le := variable_bound fit
    rw [← form] at le
    exact le.trans high
  · change 65536*(16*A)*H^31*H ≤ s.n
    have eq : 65536*(16*A)*H^31*H = 65536*s.N := by change _ = 65536*(16*A*H^32); ring
    rw [eq]
    exact (Nat.mul_le_mul large nbound).trans ((show H*H^33 = H^34 by ring).le.trans poly)
  · have short : 16*L ≤ H := (Nat.mul_le_mul_right L (by omega : 16 ≤ A)).trans_eq div
    have h := Nat.mul_le_mul_left (2^H) (short.trans (below_two H).le)
    rw [← pow_add] at h
    change 2^H * (16*L) ≤ s.n
    apply h.trans
    apply LE.le.trans _ lim
    exact absorb (by omega)
  · have first := large_pow large (by decide : (2:ℕ) < 5)
    have second := large_pow large (by decide : (3:ℕ) < 5)
    change 2^(H^2*H+3*H^2) ≤ s.n
    apply LE.le.trans _ size
    apply absorb
    linarith only [first,second,Nat.zero_le (H^5)]
  · have j : 2^(16*u) ≤ H := by rw [form]; exact absorb (by omega)
    change 2^(2^(16*u)) ≤ s.n
    apply LE.le.trans _ lim
    exact absorb (j.trans (by omega))
  intro c few
  have rare := (atSize c few).rare
  change 2*s.names c ≤ 2^(H^5) at rare
  change s.names c ≤ s.n
  omega

/-- If log₂ n times log₂ m is at most C m, then the log of any
fixed power of n is eventually bounded by m / (2 log₂(m)^(3/4)).
Logs here are integer floors. We use fourth powers to avoid rounding
and leave a factor of two for changing conventions. -/
theorem fourth_power {C n m : ℕ} (time : Nat.log 2 n * Nat.log 2 m ≤ C*m)
    (dim : ∃ d : ℕ, n = 2^d) (p : ℕ)
    (large : 2^((2*p*C)^4+1) ≤ m) :
    (2 * Nat.log 2 (n^p))^4 * (Nat.log 2 m)^3 ≤ m^4 := by
  obtain ⟨d,rfl⟩ := dim
  rw [Nat.log_pow (by decide)] at time
  rw [← pow_mul,Nat.log_pow (by decide)]
  have enough := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have pos : 0 < Nat.log 2 m := by omega
  have budget : 2*(d*p)*Nat.log 2 m ≤ (2*p*C)*m := by
    linarith only [Nat.mul_le_mul_left (2*p) time]
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*(d*p)*Nat.log 2 m)^4 := by ring
    _ ≤ (2*p*C*m)^4 := Nat.pow_le_pow_left budget _
    _ = (2*p*C)^4*m^4 := mul_pow _ _ _
    _ ≤ m^4 * Nat.log 2 m := (Nat.mul_le_mul_right _ (by omega : (2*p*C)^4 ≤ Nat.log 2 m)).trans_eq (mul_comm _ _)

end Direct.Numeric
