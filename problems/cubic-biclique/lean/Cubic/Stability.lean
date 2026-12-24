import Cubic.Plan
import Cubic.Union
import Cubic.CountMeasure

/-! The two estimates of Section 5 and the equality criterion
after the diagonal normalization has been supplied. -/
noncomputable section
namespace Cubic.Stability
open Finset Realization
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {H W : Matrix S S ℝ} {μ a : S → ℝ} {b c : ℝ}

private theorem fees (h : Normal W μ)
    (hw : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ b) :
    Fees (cost W) (share W) W μ (eta (K W μ) b) := by
  refine ⟨h,prices h,single h hw,zero_lt_one.trans_le (one_le_K h),ninth h,?_,?_⟩
  · intro x
    have hp := Pair.outer_nonneg h x
    change (Pair.outer W μ x ^ (1 / ((↑(2 : ℕ) : ℝ) * ↑(3 : ℕ)))) ^ 6 = _
    rw [show (1 : ℝ) / (↑(2 : ℕ) * ↑(3 : ℕ)) = (↑(6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hp (by decide)
  · intro x y
    have hp := joint_nonneg h x y
    change (joint W μ x y ^ (1 / ((↑(1 : ℕ) : ℝ) * ↑(3 : ℕ)))) ^ 3 = _
    rw [show (1 : ℝ) / (↑(1 : ℕ) * ↑(3 : ℕ)) = (↑(3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hp (by decide)

noncomputable def rate (W : Matrix S S ℝ) (μ : S → ℝ) (b : ℝ) : ℝ :=
  delta (eta (K W μ) b) (rho W μ)

theorem rate_range (h : Normal W μ) (hv : Varies W μ) (hl : eta (K W μ) b < 1) :
    0 < rate W μ b ∧ rate W μ b < 1 := by
  have hk := zero_lt_one.trans_le (one_le_K h)
  obtain ⟨hρ,hρ'⟩ := rho_bounds h hk hv
  exact delta_range (eta_pos hk b) hl hρ hρ'

theorem original_stability (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hv : Varies W (fun i => a i ^ 3))
    (hb : 2 / 9 ≤ b) (hl : eta (K W (fun i => a i ^ 3)) b < 1)
    (hw : (∑ x, a x ^ 3 * wheel W (fun i => a i ^ 3) x) ≤ K W (fun i => a i ^ 3) ^ b)
    (he : E.Simple) (h3 : E.CubicGraph) :
    Z E H ^ 6 ≤ (rate W (fun i => a i ^ 3) b ^ outsideCount E) ^ 6 *
      Z K33 H ^ Fintype.card V := by
  have hp := eta_pos (zero_lt_one.trans_le (one_le_K h)) b
  have hn := weighted_stability (fees h hw) hp hl hv product_rule
    (fun _ _ v => admissible_bound h hb hw v) he h3
  rw [Z_K33]
  exact transport he h3 hc hf hn

theorem benchmark_pos (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (hf : ∀ i j, H i j = c * a i * a j * W i j) :
    0 < Z K33 H := by
  rw [Z_K33, K_scale hf]
  exact mul_pos (pow_pos hc _) (zero_lt_one.trans_le (one_le_K h))

omit [DecidableEq S] in
theorem equality_criterion {r : ℝ} (he : E.Simple) (hs : ∀ i j, H i j = H j i)
    (hp : 0 < r) (hl : r < 1) (hk : 0 < Z K33 H)
    (hb : Z E H ^ 6 ≤ (r ^ outsideCount E) ^ 6 * Z K33 H ^ Fintype.card V) :
    Z E H ^ 6 = Z K33 H ^ Fintype.card V ↔ outsideCount E = 0 := by
  refine ⟨?_,union_eq he hs⟩
  intro eq
  by_contra hne
  have ht : r ^ outsideCount E < 1 := pow_lt_one₀ hp.le hl hne
  have hsix : (r ^ outsideCount E) ^ 6 < 1 :=
    pow_lt_one₀ (pow_pos hp _).le ht (by decide)
  exact (hb.trans_lt (mul_lt_of_lt_one_left (pow_pos hk _) hsix)).ne eq

end Cubic.Stability
