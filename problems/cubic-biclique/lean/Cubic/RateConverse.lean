import Cubic.RateSquare
import Cubic.RateCubeGraph
import Cubic.RateScale
import Cubic.Stability

/-! A converse bound on every candidate rate, using the cube alone. -/
noncomputable section
namespace Cubic.Rate
open Finset Pair Stability

variable {S : Type*} [Fintype S] {W H : Matrix S S ℝ} {μ a : S → ℝ} {c : ℝ}

theorem cube_identity (W : Matrix S S ℝ) (μ : S → ℝ) :
    part cube W (fun _ => μ) = square (weight W μ) (cross W) := by
  rw [part,cube_sum]
  simp only [square,av,mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun t _ => cube_term W μ p q r t

theorem cube_value (h : Normal W μ) :
    K W μ ≤ part cube W (fun _ => μ) ^ 6 := by
  have hs := (fourth_range h).1
  have h₁ : 1 + 24 * fourth W μ ≤ (1 + fourth W μ) ^ 24 := by
    simpa using one_add_mul_le_pow (by linarith only [hs] : -2 ≤ fourth W μ) 24
  rw [cube_identity]
  apply (K_bounds h).2.trans (h₁.trans ?_)
  rw [show (24 : ℕ) = 4 * 6 from rfl,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (edge_square h) _

private theorem cube_exponent {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (hv : k ≤ d ^ 48 * k ^ 8) : k ^ (-7/48 : ℝ) ≤ d := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hk.le _) hd (by decide : (48 : ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hk 8)
  rw [← Real.rpow_mul_natCast hk.le,← Real.rpow_natCast k 8,← Real.rpow_add hk,
    show (-7/48 : ℝ) * ↑(48 : ℕ) + ↑(8 : ℕ) = 1 by norm_num, Real.rpow_one,Real.rpow_natCast]
  exact hv

variable [DecidableEq S]

theorem converse (h : Normal W (fun i => a i ^ 3)) (hc : 0 < c) (ha : ∀ i, 0 ≤ a i)
    (hn : ∀ i j, 0 ≤ H i j) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hb : Z cube H ≤ δ ^ outsideCount cube * Z K33 H ^ ((Fintype.card (Fin 8) : ℝ) / 6)) :
    kappa H ^ (-7 / 48 : ℝ) ≤ δ := by
  rw [(scalar_id h hc ha hf).2]
  apply cube_exponent (K_pos h) hd
  apply (cube_value h).trans
  have hk := benchmark_pos h hc hf
  obtain ⟨he,h₃,h₁₂⟩ := cube_valid
  have hp := pow_le_pow_left₀ (Z_nonneg _ hn) hb 6
  rw [cube_outside,Fintype.card_fin,mul_pow,← pow_mul,
    ← Real.rpow_mul_natCast hk.le,
    show (↑(8 : ℕ) / 6 : ℝ) * ↑(6 : ℕ) = ↑(8 : ℕ) by norm_num,
    Real.rpow_natCast,Z_scale he h₃ hf,h₁₂,Z_K33,K_scale hf] at hp
  rw [mul_pow,mul_pow (c ^ 9),← pow_mul c,← pow_mul c,
    show (8 : ℕ) * 6 = 48 from rfl,show (12 : ℕ) * 6 = 72 from rfl,
    mul_left_comm (δ ^ 48) (c ^ 72)] at hp
  exact le_of_mul_le_mul_left hp (pow_pos hc 72)

end Cubic.Rate
