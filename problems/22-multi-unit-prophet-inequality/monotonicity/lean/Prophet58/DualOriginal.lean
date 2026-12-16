import Prophet58.Dual
import Prophet58.LayerPay

/-! The supporting lines used for the shared decision can be obtained
from any one ordinary law in the problem. The normalization does not
require an attaining minimizing distribution. -/
namespace Prophet58.Dual
noncomputable section
open MeasureTheory Threshold

variable (L : Law)

def oddsValue (z : ℝ) :=
  (1+max z 0) * Threshold.integrated L (1/(1+max z 0)) / mean L - 1

def table (j b : ℕ) := online L (j+b) j / mean L - j

theorem odds_line {z : ℝ} (hz : 0 ≤ z) :
    mean L * (1 + oddsValue L z) =
      ∫ t, min 1 (freq L t * (1+z)) ∂heights := by
  have p : 0 < mean L := L.positive
  have a : 0 < 1+z := by positivity
  rw [oddsValue, max_eq_left hz,add_comm 1 (_ - 1),sub_add_cancel, mul_div_cancel₀ _ p.ne',
    Threshold.integrated,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    dsimp only [portion]
    rw [max_eq_left (by positivity : 0 ≤ 1 / (1+z)),mul_min_of_nonneg _ _ a.le,
        mul_div_cancel₀ _ a.ne', mul_comm]

theorem odds_step (j b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    mean L * (1 + oddsValue L z) + online L (j+b+1) j +
      z*online L (j+b+1) (j+1) ≤
         (1+z)*online L (j+b+2) (j+1) := by
  rw [odds_line L hz]
  simpa only [layer,one_mul] using row_value L (j+b+1) j zero_le_one hz

theorem table_zero (j : ℕ) : table L j 0 = 0 := by
  have p : 0 < mean L := L.positive
  rw [table,Nat.add_zero,online_full L _ _ le_rfl,
    mul_div_cancel_right₀ _ p.ne',sub_self]

theorem table_bottom (b : ℕ) : table L 0 b = 0 := by
  cases b <;> simp [table,online]

theorem time_step (i j : ℕ) :
    online L i (j+1) ≤ online L (i+1) (j+1) := by
  conv_rhs => rw [online]
  have h := integral_mono (integrable_const (μ := L.μ) (online L i (j+1)))
    ((L.finite.add (integrable_const (online L i j))).sup
      (integrable_const (online L i (j+1))))
    (fun x => le_max_right (x+online L i j) _)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using h

theorem scale_table (j b : ℕ) :
    mean L * table L j b = online L (j+b) j - mean L * j := by
  have p : 0 < mean L := L.positive
  rw [table,mul_sub,mul_div_cancel₀ _ p.ne']

theorem table_supports : Supports (oddsValue L) (table L) := by
  have p : 0 < mean L := L.positive
  refine ⟨?_,table_zero L,table_bottom L,?_,?_⟩
  · have hd : ∀ z : ℝ, 1 + max z 0 ≠ 0 := fun z =>
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _))
    have hc : Continuous (fun z : ℝ => Threshold.integrated L (1/(1+max z 0))) := by
      have hu : Continuous (fun z : ℝ => 1/(1+max z 0)) :=
        continuous_const.div (continuous_const.add (continuous_id.max continuous_const)) hd
      exact (continuous_reward L).comp hu
    unfold oddsValue
    exact ((Continuous.mul (by fun_prop) hc).div_const _).sub continuous_const
  · intro j b
    cases b with
    | zero => simp [H,previous,table_zero]
    | succ b =>
      rw [H,previous,sub_nonneg,table,table,Nat.add_succ (j+1) b]
      exact sub_le_sub
        (div_le_div_of_nonneg_right (time_step L _ _) p.le) le_rfl
  · intro j b z hz
    cases b with
    | zero =>
      have a := (part_range L (1/(1+z))).2
      rw [A,H,previous,table_zero,table_zero,if_neg (Nat.succ_ne_zero j)]
      simp only [sub_zero,sub_neg_eq_add,zero_add,mul_one]
      unfold oddsValue
      rw [max_eq_left hz,sub_le_iff_le_add, div_le_iff₀ p, add_comm z]
      exact mul_le_mul_of_nonneg_left a (by positivity)
    | succ b =>
      apply le_of_mul_le_mul_left _ p
      rw [A,H,previous,mul_add,mul_sub,mul_left_comm (mean L) z,mul_sub,
          scale_table,scale_table,scale_table]
      rw [show j+1+(b+1)=j+b+2 by omega,show j+1+b=j+b+1 by omega,
          show j+(b+1)=j+b+1 by omega,Nat.cast_succ]
      linarith only [odds_step L j b hz]

end
end Prophet58.Dual
