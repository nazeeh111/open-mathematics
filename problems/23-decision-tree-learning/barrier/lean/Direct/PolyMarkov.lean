import Direct.PolyMarkovCompare
import Direct.PolyWave

/-! A one-sided endpoint Markov bound by comparison with a dyadic wave. -/

open Polynomial

namespace Direct.PolySign

/-- The least dyadic degree covering `D` costs at most a factor of two. -/
private theorem dyadic_degree {D : ℕ} (hD : 1 ≤ D) :
    ∃ k : ℕ, D ≤ 2^k ∧ 2^k ≤ 2 * D := by
  have hex : ∃ k : ℕ, D ≤ 2^k := ⟨D, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases e : Nat.find hex with
  | zero => rw [pow_zero]; omega
  | succ i =>
    have hi : 2^i < D := lt_of_not_ge (Nat.find_min hex (by rw [e]; exact Nat.lt_succ_self i))
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hi.le

/-- For a polynomial bounded in absolute value on `[0,1]`, the size of the
downward slope at zero is bounded by eight times the degree bound squared
times the height bound. The linear coefficient is the derivative at zero. -/
theorem endpoint_bound {D : ℕ} (hD : 1 ≤ D) (p : Polynomial ℝ) (hd : p.natDegree ≤ D)
    {L : ℝ} (hl : 0 ≤ L) (hb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ L) :
    -(p.coeff 1) ≤ 8 * (D : ℝ)^2 * L := by
  obtain ⟨k, hk, hk'⟩ := dyadic_degree hD
  obtain ⟨w, a, hw, hc, ha0, ha, han, halt⟩ := wave_exists k
  have hw1 : 0 < w.coeff 1 := by rw [hc]; exact pow_pos (by norm_num) _
  apply (endpoint_of_alternation w a hw hw1 ha0 ha han halt p (hd.trans hk) hb).trans
  apply mul_le_mul_of_nonneg_right _ hl
  have hkR : ((2^k : ℕ) : ℝ) ≤ 2 * D := by exact_mod_cast hk'
  have heq : w.coeff 1 = ((2^k : ℕ) : ℝ)^2 := by
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num
  calc
    2 * w.coeff 1 = 2 * ((2^k : ℕ) : ℝ)^2 := by rw [heq]
    _ ≤ 2 * (2 * (D : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 2) zero_le_two
    _ = 8 * (D : ℝ)^2 := by ring

end Direct.PolySign
