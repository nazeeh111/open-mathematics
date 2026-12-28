import Direct.TwinVolume

/-! From extreme-word certificates and a mistake allowance to uniform error. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I] [Fintype I]
  {t : Test I} {M k d : ℕ} {f : (I → Bool) → Bool}

def mistakes (t : Test I) (f : (I → Bool) → Bool) :=
  univ.filter fun x => t.run x ≠ f x

theorem mass (fr : fresh t) (up : Monotone f)
    (fee : ∀ x, errors t x ≤ M)
    (correct : ∀ x, length t x < d → f (corner t x) = t.run x) :
    4^d * (mistakes t f).card ≤ 3^d * 2^M * Fintype.card (I → Bool) := by
  have step (x : I → Bool) (m : x ∈ mistakes t f) :
      2^d ≤ 2^M * reward d t x := by
    have h : d ≤ length t x := by
      by_contra! short
      exact (mem_filter.mp m).2 (certify up (correct x short))
    exact (survival x h).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (fee x)))
  have a : (mistakes t f).card * 2^d ≤ 2^M * total d t := by
    calc
      _ = ∑ _x ∈ mistakes t f, 2^d := by simp
      _ ≤ ∑ x ∈ mistakes t f, 2^M * reward d t x := sum_le_sum step
      _ ≤ ∑ x, 2^M * reward d t x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [← mul_sum];rfl
  calc
    _ = ((mistakes t f).card * 2^d) * 2^d := by
      rw [show (4:ℕ) = 2*2 by decide,mul_pow]
      ring
    _ ≤ (2^M * total d t) * 2^d := Nat.mul_le_mul_right _ a
    _ = 2^M * (2^d * total d t) := by ring
    _ ≤ 2^M * (3^d * Fintype.card (I → Bool)) := Nat.mul_le_mul_left _ (expectation d fr)
    _ = _ := by ring

theorem factor (M k : ℕ) :
    2^k * (3^(3*(M+k)) * 2^M) ≤ 4^(3*(M+k)) := by
  calc
    _ = (3^3 * 2)^(M+k) := by rw [mul_pow,← pow_mul,pow_add 2 M k];ring
    _ ≤ (4^3)^(M+k) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [pow_mul]

theorem uniform (fr : fresh t) (up : Monotone f)
    (fee : ∀ x, errors t x ≤ M)
    (correct : ∀ x, length t x < 3*(M+k) → f (corner t x) = t.run x) :
    2^k * (mistakes t f).card ≤ Fintype.card (I → Bool) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^(3*(M+k)) from Nat.pow_pos (by decide))
  calc
    _ = 2^k * (4^(3*(M+k)) * (mistakes t f).card) := by ring
    _ ≤ 2^k * (3^(3*(M+k)) * 2^M * Fintype.card (I → Bool)) :=
      Nat.mul_le_mul_left _ (mass fr up fee correct)
    _ ≤ _ := by
      rw [← mul_assoc (2^k)]
      exact Nat.mul_le_mul_right _ (factor M k)

end Direct.Twin
