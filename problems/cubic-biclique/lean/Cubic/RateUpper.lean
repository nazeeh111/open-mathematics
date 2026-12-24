import Cubic.RateEta
import Cubic.RateScale
import Cubic.Stability

/-! The same explicit rate works for every finite interaction matrix. -/
noncomputable section
namespace Cubic.Rate
open Finset Stability

private lemma rate_from_deficit {k s x : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hx : 0 < x) (h₁ : k ≤ 1 + 24 * s) (h₂ : s / (150 * 39 ^ 2) ≤ 1 - x) :
    x ^ (1 / 188 : ℝ) ≤ k ^ (-1 / 2 ^ 30 : ℝ) := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hk _)).mp
  rw [Real.log_rpow hx,Real.log_rpow hk]
  linarith only [hs,h₁,h₂,Real.log_le_sub_one_of_pos hk,Real.log_le_sub_one_of_pos hx]

variable {S : Type*} [Fintype S] [DecidableEq S]
  {H W : Matrix S S ℝ} {μ a : S → ℝ} {c : ℝ}

theorem improved (h : Normal W μ) (hv : Varies W μ) :
    delta (paperEta W μ) (rho W μ) ≤ K W μ ^ (-1 / 2 ^ 30 : ℝ) := by
  have hk := K_pos h
  have hs := (fourth_range h).1
  obtain ⟨h₀,hr⟩ := quantitative h
  have h₁ := h₀.trans (min_le_right _ _)
  obtain ⟨b,_,_,he⟩ := paper_exponent h
  have hp : 0 < paperEta W μ := (eta_pos hk b).trans_eq he
  apply max_le
  · apply le_trans _ (rate_from_deficit hk hs hp h₁ (by linarith only [hs,triangle h]))
    exact Real.rpow_le_rpow_of_exponent_ge hp (paperEta_lt h hv).le (by norm_num)
  · exact rate_from_deficit hk hs (rho_bounds h hk hv).1 h₁ hr

theorem explicit_bound {V : Type*} [Fintype V] [DecidableEq V] {E : Edges V}
    (h : Normal W (fun i => a i ^ 3)) (hc : 0 < c) (ha : ∀ i, 0 ≤ a i)
    (hn : ∀ i j, 0 ≤ H i j) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hv : Varies W (fun i => a i ^ 3)) (he : E.Simple) (h3 : E.CubicGraph) :
    Z E H ≤ (kappa H ^ (-1 / 2 ^ 30 : ℝ)) ^ outsideCount E *
      Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  obtain ⟨b,hb,hw,het⟩ := paper_exponent h
  have hl := het.trans_lt (paperEta_lt h hv)
  have hp := (rate_range h hv hl).1
  have hk := (benchmark_pos h hc hf).le
  have hz := original_stability h hc hf hv hb hl hw he h3
  rw [(scalar_id h hc ha hf).2]
  apply (root_six (Z_nonneg E hn) hk (pow_nonneg hp.le _) hz).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hk _)
  apply pow_le_pow_left₀ hp.le
  rw [rate,het]
  exact improved h hv

end Cubic.Rate
