import Direct.FanFront
import Direct.FanSides

/-! A discrete gate weight that needs no logarithms. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

/-- A computable integer lower bound on the logarithmic cost of a mixed gate. -/
def weight (a c q : ℕ) : ℕ :=
  let d := if c = 0 then 1 else 0
  max (max q (a - (q+d))) d

theorem weight_enough (a c q : ℕ) :
    (weight a c q = 0 → c ≠ 0 ∧ q = 0 ∧ a = 0) ∧
    (weight a c q ≠ 0 → q+1+a ≤ 5*weight a c q) := by
  unfold weight
  dsimp
  split <;> omega

theorem weight_lower {s a c q : ℕ} {B : ℝ}
    (h : envelope s a c (q+1) B) (size : 2*q+1 ≤ c+s) (ha : a ≤ s)
    (bottom : c = 0 → 2 ≤ B^2) (pos : 0 ≤ B) :
    (2:ℝ)^(weight a c q) ≤ B^2 := by
  have head := block_cost h size bottom pos
  by_contra! small
  have nq : q < weight a c q :=
    lt_of_not_ge fun u => (not_lt_of_ge
      ((pow_le_pow_right₀ (by norm_num) u).trans head)) small
  obtain ⟨w,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show weight a c q ≠ 0 by omega)
  rw [e] at small
  have side := side_cost ha h pos small
  by_cases z : c = 0
  · have hi : 1 < w+1 := lt_of_not_ge fun u => (not_lt_of_ge
      ((pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) u).trans
        (by simpa only [pow_one] using bottom z))) small
    simp only [weight,z,if_true] at nq e side
    omega
  simp only [weight,if_neg z] at nq e side
  omega

theorem volume_one {ps : List Pole} {W : ℕ}
    (lo : (2:ℝ)^W ≤ volume ps ^ 2) : 1 ≤ volume ps := by
  have hi : 1 ≤ (2:ℝ)^W := one_le_pow₀ (by norm_num)
  nlinarith [volume_pos ps]

/-- Fix any pair of values in each mixed child. If all combinations
are available then the parent pays for all the children at once. -/
theorem mixed_envelope {s a q : ℕ} {ps : List Pole} {N : ℝ}
    (pos : 0 < volume ps) (full : ∀ xs ys zs ws, corner ps xs → corner ps ys →
      cube s a zs → cube s a ws →
      ‖pass (q+1) (xs++zs) - pass (q+1) (ys++ws)‖ ≤ 2*N) :
    envelope s a ps.length (q+1) (N / volume ps) := by
  cases ps with
  | nil =>
    unfold envelope
    simp only [List.length_nil,if_true,volume,div_one]
    exact fun x y hx hy => full [] [] x y .nil .nil hx hy
  | cons p ps =>
    unfold envelope
    rw [if_neg (by simp)]
    intro x hx
    exact (le_div_iff₀' pos).mpr
      (variation _ _ _ _ _ (fun u v hu hv => full u v x x hu hv hx hx))

theorem weight_product {s a q W : ℕ} {ps : List Pole} {N : ℝ}
    (size : 2*q+1 ≤ ps.length+s) (ha : a ≤ s)
    (vol : (2:ℝ)^W ≤ volume ps ^ 2)
    (pos : 0 ≤ N) (bottom : ps.length = 0 → 2 ≤ N^2)
    (full : ∀ xs ys zs ws, corner ps xs → corner ps ys →
      cube s a zs → cube s a ws →
      ‖pass (q+1) (xs++zs) - pass (q+1) (ys++ws)‖ ≤ 2*N) :
    (2:ℝ)^(weight a ps.length q + W) ≤ N^2 := by
  have vp : 0 < volume ps := lt_of_lt_of_le zero_lt_one (volume_one vol)
  have h := weight_lower (mixed_envelope vp full) size ha (fun e => by
    have a := bottom e
    have ev := List.length_eq_zero_iff.mp e
    simpa only [ev,volume,div_one] using a) (div_nonneg pos vp.le)
  rw [div_pow] at h
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left vol (by positivity)).trans
    ((le_div_iff₀ (by positivity)).mp h)

end Direct.Fan
