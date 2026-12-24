import Cubic.LowerPower

/-!
A nonconstant kernel on the positive-mass spins gives a strictly positive
four-cycle moment for 1 − W. This makes the ninth-power estimate strict.
-/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Endpoints of zero mass are deliberately excluded from this condition. -/
def Varies (W : Matrix S S ℝ) (μ : S → ℝ) : Prop :=
  ∃ i j, 0 < μ i ∧ 0 < μ j ∧ W i j ≠ 1

private theorem gram_pos (h : Normal W μ) (hv : Varies W μ) :
    0 < ∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2 := by
  obtain ⟨i,j,hi,hj,hw⟩ := hv
  have ha : centered W i j ≠ 0 := sub_ne_zero.mpr hw.symm
  have hd : 0 < ∑ k, μ k * centered W i k * centered W i k := by
    simp_rw [mul_assoc, ← pow_two]
    exact sum_pos' (fun k _ => mul_nonneg (h.mass k) (sq_nonneg _))
      ⟨j,mem_univ _,mul_pos hj (sq_pos_of_ne_zero ha)⟩
  exact sum_pos' (fun u _ => mul_nonneg (h.mass u)
      (sum_nonneg fun v _ => mul_nonneg (h.mass v) (sq_nonneg _)))
    ⟨i,mem_univ _,mul_pos hi (sum_pos' (fun v _ => mul_nonneg (h.mass v) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos hi (pow_pos hd 2)⟩)⟩

private theorem bernoulli_strict {s : ℝ} (hs : 0 < s) :
    (1 + (16 / 3 : ℝ) * s) ^ 9 < (1 + 3 * s) ^ 16 := by
  rw [← sub_pos]
  ring_nf
  positivity

theorem wheel_strict_of_upper (h : Normal W μ) (hv : Varies W μ)
    {r : ℝ} (hu : r ≤ 1 + (16 / 3 : ℝ) *
      (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2)) :
    1 < K W μ ∧ r ^ 9 < K W μ ^ 8 := by
  let s := ∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2
  have hs : 0 < s := gram_pos h hv
  constructor
  · have hp : 1 < (1 + 3 * s) ^ 2 := by nlinarith [sq_nonneg s]
    exact hp.trans_le (K_lower h)
  calc
    _ ≤ (1 + (16 / 3 : ℝ) * s) ^ 9 := (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_le_pow.mpr hu
    _ < (1 + 3 * s) ^ 16 := bernoulli_strict hs
    _ = ((1 + 3 * s) ^ 2) ^ 8 := pow_mul _ 2 8
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (K_lower h) 8

end Cubic
