import Cubic.Joint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Equation (5.1). We use densities relative to μ, so all mass-zero
spins can be retained even in the equality analysis. -/
noncomputable section
namespace Cubic.Stability
open Pair Finset
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

noncomputable def marginal (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) := outer W μ x / K W μ

noncomputable def conditional (W : Matrix S S ℝ) (μ : S → ℝ) (x y : S) :=
  joint W μ x y / outer W μ x

noncomputable def affinity (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) :=
  ∑ y, μ y * Real.sqrt (conditional W μ x y * marginal W μ y)

noncomputable def gain (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) :=
  affinity W μ x ^ (1 / 3 : ℝ)

noncomputable def rho (W : Matrix S S ℝ) (μ : S → ℝ) :=
  ∑ x, μ x * (marginal W μ x * gain W μ x)

theorem marginal_pos (h : Normal W μ) (hK : 0 < K W μ) {x : S} (hx : 0 < μ x) :
    0 < marginal W μ x := div_pos (outer_pos h hx) hK

theorem marginal_mean (h : Normal W μ) (hK : 0 < K W μ) :
    ∑ x, μ x * marginal W μ x = 1 := by
  simp only [marginal, ← mul_div_assoc, ← sum_div, outer_mean h, div_self hK.ne']

theorem cond_mean (h : Normal W μ) {x : S} (hx : 0 < μ x) :
    ∑ y, μ y * conditional W μ x y = 1 := by
  simp only [conditional, ← mul_div_assoc, ← sum_div, joint_mean h, div_self (outer_pos h hx).ne']

theorem affinity_nonneg (h : Normal W μ) (x : S) : 0 ≤ affinity W μ x :=
  sum_nonneg fun y _ => mul_nonneg (h.mass y) (Real.sqrt_nonneg _)

theorem gain_nonneg (h : Normal W μ) (x : S) : 0 ≤ gain W μ x :=
  Real.rpow_nonneg (affinity_nonneg h x) _

theorem gain_cube (h : Normal W μ) (x : S) :
    gain W μ x ^ 3 = affinity W μ x := by
  rw [gain,one_div]
  exact Real.rpow_inv_natCast_pow (affinity_nonneg h x) (by decide : (3 : ℕ) ≠ 0)

private theorem density_le (h : Normal W μ) (hK : 0 < K W μ) (x y : S) :
    μ y * Real.sqrt (conditional W μ x y * marginal W μ y) ≤
      μ y * ((conditional W μ x y + marginal W μ y) / 2) := by
  have hp := div_nonneg (joint_nonneg h x y) (outer_nonneg h x)
  have hb := div_nonneg (outer_nonneg h y) hK.le
  unfold conditional marginal
  apply mul_le_mul_of_nonneg_left _ (h.mass y)
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  nlinarith only [sq_nonneg (joint W μ x y / outer W μ x - outer W μ y / K W μ)]

private theorem density_mean (h : Normal W μ) (hK : 0 < K W μ) {x : S} (hx : 0 < μ x) :
    ∑ y, μ y * ((conditional W μ x y + marginal W μ y) / 2) = 1 := by
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib,
    marginal_mean h hK, cond_mean h hx]
  norm_num

private theorem affinity_lt (h : Normal W μ) (hK : 0 < K W μ) {x y : S}
    (hx : 0 < μ x) (hy : 0 < μ y)
    (hne : K W μ * joint W μ x y ≠ outer W μ x * outer W μ y) :
    affinity W μ x < 1 := by
  have hn : conditional W μ x y ≠ marginal W μ y := by
    intro he
    have := (div_eq_div_iff (outer_pos h hx).ne' hK.ne').mp he
    exact hne (by rw [mul_comm, this, mul_comm])
  refine lt_of_lt_of_eq (sum_lt_sum (fun i _ => density_le h hK x i) ?_)
    (density_mean h hK hx)
  refine ⟨y,mem_univ _,mul_lt_mul_of_pos_left ?_ hy⟩
  have hp : 0 ≤ conditional W μ x y := div_nonneg (joint_nonneg h x y) (outer_nonneg h x)
  have hb := marginal_pos h hK hy
  apply (Real.sqrt_lt (mul_nonneg hp hb.le) (by positivity)).mpr
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem rho_bounds (h : Normal W μ) (hK : 0 < K W μ) (hv : Varies W μ) :
    0 < rho W μ ∧ rho W μ < 1 := by
  obtain ⟨x,y,hx,hy,hd⟩ := dependent h hK hv
  constructor
  · have hp : 0 < conditional W μ x x := div_pos (joint_diag h x) (outer_pos h hx)
    have ha : 0 < affinity W μ x := sum_pos'
      (fun i _ => mul_nonneg (h.mass i) (Real.sqrt_nonneg _))
      ⟨x,mem_univ _,mul_pos hx (Real.sqrt_pos_of_pos (mul_pos hp (marginal_pos h hK hx)))⟩
    refine sum_pos' (fun i _ => mul_nonneg (h.mass i) ?_)
      ⟨x,mem_univ _,mul_pos hx (mul_pos (marginal_pos h hK hx) (Real.rpow_pos_of_pos ha _))⟩
    exact mul_nonneg (div_nonneg (outer_nonneg h _) hK.le) (gain_nonneg h _)
  · have hlt : gain W μ x < 1 := Real.rpow_lt_one (affinity_nonneg h x)
      (affinity_lt h hK hx hy hd) (by norm_num : (0 : ℝ) < 1 / 3)
    apply lt_of_lt_of_eq _ (marginal_mean h hK)
    refine sum_lt_sum ?_ ⟨x,mem_univ _,mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_right (marginal_pos h hK hx) hlt) hx⟩
    intro i _
    rcases (h.mass i).eq_or_lt with hi | hi
    · rw [← hi,zero_mul,zero_mul]
    have ha : affinity W μ i ≤ 1 :=
      (sum_le_sum (fun j _ => density_le h hK i j)).trans_eq (density_mean h hK hi)
    have hg : gain W μ i ≤ 1 := Real.rpow_le_one (affinity_nonneg h i) ha
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (marginal_pos h hK hi).le hg) hi.le

end Cubic.Stability
