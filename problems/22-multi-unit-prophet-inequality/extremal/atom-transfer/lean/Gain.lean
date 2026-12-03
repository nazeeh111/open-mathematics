import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Prophet58.AtomTransfer

/-- The call-response lower bound beats the explicit prophet loss bound. -/
theorem strict_slack_gain (k N : ℕ) (u : ℕ → ℝ) (c ε r φ : ℝ)
    (hk : 1 ≤ k) (hc : 0 < c) (hε : 0 < ε) (hr : 0 ≤ r)
    (hfirst : u 1 = c * ε)
    (hstep : ∀ j, 1 ≤ j → j < k → ε * u j ≤ u (j + 1))
    (hloss : φ ≤ (N.choose (k + 1) : ℝ) * ε ^ (k + 1))
    (hsmall : r * (N.choose (k + 1) : ℝ) * ε < 1) :
    0 < c * ε ^ k * (1 - r * (N.choose (k + 1) : ℝ) * ε) ∧
      c * ε ^ k * (1 - r * (N.choose (k + 1) : ℝ) * ε) ≤ u k - r * c * φ := by
  have hresponse : ∀ j : ℕ, j + 1 ≤ k → c * ε ^ (j + 1) ≤ u (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp [hfirst]
    | succ j ih =>
      intro hj
      have hprev : j + 1 ≤ k := by omega
      have hnext : j + 1 < k := by omega
      calc
        c * ε ^ (j + 1 + 1) = ε * (c * ε ^ (j + 1)) := by rw [pow_succ]; ring
        _ ≤ ε * u (j + 1) := mul_le_mul_of_nonneg_left (ih hprev) hε.le
        _ ≤ u (j + 1 + 1) := hstep _ (by omega) hnext
  have hk' : k - 1 + 1 = k := by omega
  have hu := hresponse (k - 1) (le_of_eq hk')
  rw [hk'] at hu
  constructor
  · exact mul_pos (mul_pos hc (pow_pos hε _)) (sub_pos.mpr hsmall)
  · calc
      _ = c * ε ^ k - r * c * ((N.choose (k + 1) : ℝ) * ε ^ (k + 1)) := by
        rw [pow_succ ε k]
        ring
      _ ≤ _ := sub_le_sub hu (mul_le_mul_of_nonneg_left hloss (mul_nonneg hr hc.le))

private theorem sub_le_choose (s k : ℕ) : s - k ≤ s.choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases hs : s < k
    · have hz : s + 1 - k = 0 := by omega
      rw [hz]
      exact Nat.zero_le _
    · cases k with
      | zero => simp
      | succ k =>
        have hp : 0 < s.choose (k + 1) := Nat.choose_pos (Nat.le_of_not_gt hs)
        rw [Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one] at ih ⊢
        omega

/-- Binomial expectation of the uncapped excess above k. -/
def excess (N k : ℕ) (ε : ℝ) : ℝ :=
  ∑ s ∈ range (N + 1), (s - k : ℕ) * (N.choose s : ℝ) * ε ^ s * (1 - ε) ^ (N - s)

private theorem choose_moment_sufficient (d m : ℕ) (ε : ℝ) :
    (∑ s ∈ range (d + m + 1),
      (s.choose d : ℝ) * ((d + m).choose s : ℝ) * ε ^ s * (1 - ε) ^ (d + m - s))
      = ((d + m).choose d : ℝ) * ε ^ d := by
  rw [show d + m + 1 = d + (m + 1) by omega, sum_range_add]
  have hzero : (∑ s ∈ range d,
      (s.choose d : ℝ) * ((d + m).choose s : ℝ) * ε ^ s * (1 - ε) ^ (d + m - s)) = 0 := by
    apply sum_eq_zero
    intro s hs
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hs)]
  rw [hzero, zero_add]
  have hbin : (∑ i ∈ range (m + 1), ε ^ i * (1 - ε) ^ (m - i) * (m.choose i : ℝ)) = 1 := by
    rw [← add_pow, show ε + (1 - ε) = 1 by ring, one_pow]
  calc
    _ = ((d + m).choose d : ℝ) * ε ^ d *
        (∑ i ∈ range (m + 1), ε ^ i * (1 - ε) ^ (m - i) * (m.choose i : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hmem : d + i ≤ d + m := by have := mem_range.mp hi; omega
      have hd : d ≤ d + i := by omega
      have hchoose := congrArg (fun v : ℕ => (v : ℝ)) (Nat.choose_mul hmem hd)
      have hcoeff : ((d + m).choose (d + i) : ℝ) * ((d + i).choose d : ℝ) =
          ((d + m).choose d : ℝ) * (m.choose i : ℝ) := by
        simpa using hchoose
      rw [Nat.add_sub_add_left, pow_add]
      calc
        _ = (((d + m).choose (d + i) : ℝ) * ((d + i).choose d : ℝ)) *
          (ε ^ d * ε ^ i * (1 - ε) ^ (m - i)) := by ring
        _ = _ := by rw [hcoeff]; ring
    _ = _ := by rw [hbin, mul_one]

/-- The binomial excess has the required (k+1)-st order upper bound. -/
theorem excess_le (N k : ℕ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    excess N k ε ≤ (N.choose (k + 1) : ℝ) * ε ^ (k + 1) := by
  unfold excess
  by_cases hd : k + 1 ≤ N
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [← choose_moment_sufficient]
    apply sum_le_sum
    intro s _
    have hchoose : ((s - k : ℕ) : ℝ) ≤ (s.choose (k + 1) : ℝ) := by
      exact_mod_cast sub_le_choose s k
    have hnonneg : 0 ≤ (((k + 1 + m).choose s : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose hnonneg)
        (pow_nonneg hε₀ _)) (pow_nonneg (sub_nonneg.mpr hε₁) _)
  · have hzero : (∑ s ∈ range (N + 1),
        (s - k : ℕ) * (N.choose s : ℝ) * ε ^ s * (1 - ε) ^ (N - s)) = 0 := by
      apply sum_eq_zero
      intro s hs
      have hsk : s ≤ k := by have := mem_range.mp hs; omega
      simp [Nat.sub_eq_zero_of_le hsk]
    rw [hzero]
    exact mul_nonneg (by positivity) (pow_nonneg hε₀ _)

#print axioms strict_slack_gain
#print axioms excess_le


/-- The capped first moment of the binomial count. -/
def capped (N k : ℕ) (ε : ℝ) : ℝ :=
  ∑ s ∈ range (N + 1), (min s k : ℕ) * (N.choose s : ℝ) * ε ^ s * (1 - ε) ^ (N - s)

private theorem binomial_mean (N : ℕ) (ε : ℝ) :
    (∑ s ∈ range (N + 1), (s : ℝ) * (N.choose s : ℝ) * ε ^ s * (1 - ε) ^ (N - s)) =
      (N : ℝ) * ε := by
  cases N with
  | zero => simp
  | succ m =>
    simpa [Nat.add_comm 1 m] using choose_moment_sufficient 1 m ε

theorem excess_eq_mean_sub_capped (N k : ℕ) (ε : ℝ) :
    excess N k ε = (N : ℝ) * ε - capped N k ε := by
  rw [← binomial_mean, capped, excess, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  have hsplit : ((s - k : ℕ) : ℝ) = (s : ℝ) - (min s k : ℕ) := by
    by_cases hs : s ≤ k
    · simp [Nat.sub_eq_zero_of_le hs, min_eq_left hs]
    · have hk : k ≤ s := le_of_not_ge hs
      rw [min_eq_right hk, Nat.cast_sub hk]
  rw [hsplit]
  ring

/-- The combined strict gain when the loss is Nε minus the capped count. -/
theorem strict_slack_gain_binomial (k N : ℕ) (u : ℕ → ℝ) (c ε r : ℝ)
    (hk : 1 ≤ k) (hc : 0 < c) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 ≤ r)
    (hfirst : u 1 = c * ε)
    (hstep : ∀ j, 1 ≤ j → j < k → ε * u j ≤ u (j + 1))
    (hsmall : r * (N.choose (k + 1) : ℝ) * ε < 1) :
    0 < u k - r * c * ((N : ℝ) * ε - capped N k ε) := by
  rw [← excess_eq_mean_sub_capped]
  obtain ⟨hp, hbound⟩ := strict_slack_gain k N u c ε r (excess N k ε)
    hk hc hε₀ hr hfirst hstep (excess_le N k ε hε₀.le hε₁) hsmall
  exact hp.trans_le hbound

#print axioms excess_eq_mean_sub_capped
#print axioms strict_slack_gain_binomial

end Prophet58.AtomTransfer
