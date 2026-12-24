import Cubic.IrregularSum
import Cubic.Bic

/-! Recover the original real-power comparison from the integer certificate. -/
noncomputable section
namespace Cubic.Irregular
open Finset

theorem interval :
    1 / 2 ^ 125 < Z G M ^ 24 / comparison - 1 ∧
      Z G M ^ 24 / comparison - 1 < 1 / 2 ^ 124 := by
  obtain ⟨_,hl,hu⟩ := excess
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2 ^ 125),
    lt_div_iff₀ (by norm_num : (0:ℝ) < 2 ^ 124)]
  constructor <;> linarith only [hl,hu]

noncomputable def realProduct : ℝ :=
  ∏ e ∈ G, Z (bip (G.deg e.1) (G.deg e.2)) M ^ (1 / ((G.deg e.1 : ℝ) * G.deg e.2))

theorem cleared : realProduct ^ 24 = comparison := by
  rw [realProduct,← Finset.prod_pow,comparison]
  apply prod_congr rfl
  intro e he
  have h : 0 ≤ Z (bip (G.deg e.1) (G.deg e.2)) M := by
    rw [bip_part]
    exact bic_nonneg (fun i j => (positive i j).le) (fun _ => zero_le_one)
      (fun _ => zero_le_one) _ _
  let d := G.deg e.1 * G.deg e.2
  have hd : d ∣ 24 := valid.2.2.2 e he
  have hn : d ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hx : (1 / (d : ℝ)) * ↑(24 : ℕ) = ((24 / d : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (Nat.cast_ne_zero.mpr hn)]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [← Real.rpow_mul_natCast h,← Nat.cast_mul,hx,Real.rpow_natCast]

theorem real_reversal : realProduct < Z G M := by
  by_contra! h
  have hz : 0 ≤ Z G M := by rw [graph_value]; exact Nat.cast_nonneg _
  exact (not_le.mpr reversal) ((pow_le_pow_left₀ hz h 24).trans_eq cleared)

theorem cost_reversal :
    (∏ e ∈ G, cost M (fun _ => 1) (fun _ => 1) (G.deg e.1) (G.deg e.2)) < Z G M := by
  have h : (∏ e ∈ G, cost M (fun _ => 1) (fun _ => 1) (G.deg e.1) (G.deg e.2)) =
      realProduct := by
    unfold realProduct
    apply prod_congr rfl
    intro e _
    rw [cost,bip_part,bic_swap symmetric]
  exact h.trans_lt real_reversal

end Cubic.Irregular
