import Std

namespace GirParameters

/-- For rational δ = numerator / denominator, the natural division is
    floor(δ k / 4). In the RIR construction the address width is u = 2k. -/
def trim (numerator denominator k : Nat) : Nat :=
  (numerator * k) / (4 * denominator)

theorem trim_pos_iff (numerator denominator k : Nat) (hden : 0 < denominator) :
    0 < trim numerator denominator k ↔ 8 * denominator ≤ numerator * (2 * k) := by
  have hdiv : 0 < 4 * denominator := Nat.mul_pos (by decide) hden
  change 1 ≤ (numerator * k) / (4 * denominator) ↔ _
  rw [Nat.le_div_iff_mul_le hdiv, Nat.one_mul]
  have h₁ : 8 * denominator = 2 * (4 * denominator) := by omega
  have h₂ : numerator * (2 * k) = 2 * (numerator * k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm numerator 2, Nat.mul_assoc]
  rw [h₁, h₂]
  omega

/-- Section 5.1 uses one RIR copy for each ordered pair of addresses. -/
def copiesPerBlock (g u : Nat) : Nat :=
  (g ^ u) ^ 2

theorem copiesPerBlock_eq (g u : Nat) : copiesPerBlock g u = g ^ (2 * u) := by
  rw [copiesPerBlock, ← Nat.pow_mul, Nat.mul_comm]

theorem reciprocal_trim_block_lower_bound (denominator k g : Nat)
    (hden : 0 < denominator) (hbase : 2 ≤ g) (htrim : 0 < trim 1 denominator k) :
    2 ^ (16 * denominator) ≤ copiesPerBlock g (2 * k) := by
  have hwidth := (trim_pos_iff 1 denominator k hden).mp htrim
  simp only [Nat.one_mul] at hwidth
  rw [copiesPerBlock_eq]
  calc
    2 ^ (16 * denominator) ≤ 2 ^ (2 * (2 * k)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ g ^ (2 * (2 * k)) := Nat.pow_le_pow_left hbase _

/-- A two-cost bound with t a positive bucket count and u at least t. For every
    s with s² ≤ N, an enumeration of at least N/t binary variables or materializing
    a complete address-pair block has size at least 2^s. -/
theorem enumeration_or_block_lower_bound (N s t u g : Nat)
    (hsize : s * s ≤ N) (ht : 0 < t) (hwidth : t ≤ u) (hbase : 2 ≤ g) :
    2 ^ s ≤ max (2 ^ (N / t)) (copiesPerBlock g u) := by
  by_cases hsmall : t ≤ s
  · have hbucket : s ≤ N / t :=
      (Nat.le_div_iff_mul_le ht).mpr (Nat.le_trans (Nat.mul_le_mul_left s hsmall) hsize)
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hbucket) (Nat.le_max_left _ _)
  · have hexponent : s ≤ 2 * u := by omega
    have hblock : 2 ^ s ≤ copiesPerBlock g u := by
      rw [copiesPerBlock_eq]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexponent)
        (Nat.pow_le_pow_left hbase _)
    exact Nat.le_trans hblock (Nat.le_max_right _ _)

/-- For every proposed polynomial bound C N^d and minimum size, one input size
    defeats the bound uniformly over all admissible choices of t, u, and g. -/
theorem no_uniform_polynomial_bound (C d minimum : Nat) :
    ∃ N, minimum ≤ N ∧
      ∀ t u g, 0 < t → t ≤ u → 2 ≤ g →
        C * N ^ d < max (2 ^ (N / t)) (copiesPerBlock g u) := by
  let m := C + 4 * d + minimum + 1
  let s := 2 ^ (2 * m)
  let N := s * s
  have hm : m < 2 ^ m := Nat.lt_pow_self (by decide)
  have hs : m * m ≤ s := by
    change m * m ≤ 2 ^ (2 * m)
    rw [Nat.mul_comm 2 m, Nat.pow_mul, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.le_of_lt hm)
  have hmin : minimum ≤ N := by
    have hmmin : minimum ≤ m := by omega
    have hmone : 1 ≤ m := by omega
    have hms : m ≤ s := Nat.le_trans (by
      simpa using Nat.mul_le_mul_left m hmone) hs
    have hsone : 1 ≤ s := Nat.le_trans hmone hms
    exact Nat.le_trans (Nat.le_trans hmmin hms) (by
      simpa [N] using Nat.mul_le_mul_left s hsone)
  have hC : C < m := by omega
  have hd : 4 * d + 1 ≤ m := by omega
  have hmul : m * (4 * d + 1) ≤ m * m := Nat.mul_le_mul_left m hd
  have hexponent : C + 2 * m * 2 * d < s := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 4] at hmul
    have hnormalize : 2 * m * 2 * d = 4 * m * d := by
      rw [Nat.mul_comm (2 * m) 2, ← Nat.mul_assoc]
    omega
  refine ⟨N, hmin, ?_⟩
  intro t u g ht hu hg
  have hpolynomial : C * N ^ d ≤ 2 ^ (C + 2 * m * 2 * d) := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    rw [Nat.pow_two]
    change C * N ^ d ≤ 2 ^ C * N ^ d
    exact Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_pow_self (by decide))) (Nat.le_refl _)
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt hpolynomial (Nat.pow_lt_pow_of_lt (by decide) hexponent))
    (enumeration_or_block_lower_bound N s t u g (Nat.le_refl _) ht hu hg)

/-- In the reciprocal specialization δ = 1/g, a positive trim gives enough
    address coordinates to apply the two-cost estimate with t = g. -/
theorem reciprocal_specialization_no_uniform_polynomial_bound (C d minimum : Nat) :
    ∃ N, minimum ≤ N ∧
      ∀ k g, 2 ≤ g → 0 < trim 1 g k →
        C * N ^ d < max (2 ^ (N / g)) (copiesPerBlock g (2 * k)) := by
  obtain ⟨N, hmin, hbound⟩ := no_uniform_polynomial_bound C d minimum
  refine ⟨N, hmin, ?_⟩
  intro k g hg htrim
  have hgpos : 0 < g := by omega
  have hwidth := (trim_pos_iff 1 g k hgpos).mp htrim
  exact hbound g (2 * k) g hgpos (by omega) hg

section Examples

-- The positive-trim threshold for δ = 1/5 is k = 20.
example : trim 1 5 19 = 0 := by decide
example : trim 1 5 20 = 1 := by decide

-- Exercise the bucket-dominated and block-dominated cases respectively.
example : 2 ^ 4 ≤ max (2 ^ (16 / 1)) (copiesPerBlock 2 1) :=
  enumeration_or_block_lower_bound 16 4 1 1 2 (by decide) (by decide) (by decide) (by decide)

example : 2 ^ 4 ≤ max (2 ^ (16 / 5)) (copiesPerBlock 2 5) :=
  enumeration_or_block_lower_bound 16 4 5 5 2 (by decide) (by decide) (by decide) (by decide)

end Examples

end GirParameters

#print axioms GirParameters.trim_pos_iff
#print axioms GirParameters.copiesPerBlock_eq
#print axioms GirParameters.reciprocal_trim_block_lower_bound
#print axioms GirParameters.enumeration_or_block_lower_bound
#print axioms GirParameters.no_uniform_polynomial_bound
#print axioms GirParameters.reciprocal_specialization_no_uniform_polynomial_bound
