import Prophet58.MarginError
import Prophet58.DualOriginal

/-! For a nondecrease the test can tolerate a positive error in each
cost estimate. Taking the first k draws sharpens the quantitative
test on the unfavorable side of the comparison. -/
namespace Prophet58.Margin
noncomputable section
open Affine

variable {i j : ℕ} {b : ℝ}

theorem first_k (L : Law) (i j : ℕ) :
    (i+1:ℝ)*mean L ≤ online L (i+j+2) (i+1) := by
  have h : Monotone (fun n => online L n (i+1)) :=
    monotone_nat_of_le_succ fun n => Dual.time_step L n i
  rw [← Nat.cast_succ,← online_full L (i+1) (i+1) le_rfl]
  exact h (by omega : i+1 ≤ i+j+2)

theorem ratio_positive (i j : ℕ) : 0 < val (i+1) (i+j+2) := by
  refine lt_of_lt_of_le (by positivity : (0:ℝ) < (i+1:ℝ)/(i+j+2:ℝ)) ?_
  apply val_lower
  intro L
  have p : 0 < prophet L (i+j+2) (i+1) :=
    lt_of_lt_of_le (show 0 < mean L from L.positive) (prophet_min L (i+j+1) i)
  rw [div_le_div_iff₀ (by positivity) p]
  have m := prophet_max L (i+j+2) (i+1)
  push_cast at m
  linarith only [mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ i+1 by positivity),
    mul_le_mul_of_nonneg_right (first_k L i j) (show (0:ℝ) ≤ i+j+2 by positivity)]

theorem correction (C : Calibration i j)
    (h : val (i+1) (i+j+2) ≤ val (i+1) (i+j+3)) :
    (i+1:ℝ)*(j+2:ℝ)*(val (i+1) (i+j+3)/val (i+1) (i+j+2)-1)
      ≤ cost (j+2) C.t - deficit C.t := by
  have h0 : 0 ≤ cost (j+2) C.t - deficit C.t := by
    by_contra! e
    have f : 0 < deficit C.t - cost (j+2) C.t := by linarith only [e]
    have q := C.comparison
    dsimp only at q
    have w := lt_min (div_pos f (by positivity : (0:ℝ) < (j+2:ℝ)*(i+j+2:ℝ)))
      (div_pos f (by positivity : (0:ℝ) < j+2))
    linarith only [h,w,q]
  let x := cost (j+2) C.t - deficit C.t
  have hx : 0 ≤ x := h0
  have p : 0 < (i+1:ℝ)*(j+2:ℝ)+x := by positivity
  have a : (i+1:ℝ)*(j+2:ℝ)*val (i+1) (i+j+3)/((i+1:ℝ)*(j+2:ℝ)+x)
      ≤ val (i+1) (i+j+2) := by
    apply val_lower
    intro L
    have hp : 0 < prophet L (i+j+2) (i+1) :=
      lt_of_lt_of_le (show 0 < mean L from L.positive) (prophet_min L (i+j+1) i)
    rw [div_le_div_iff₀ p hp]
    have u := mul_le_mul_of_nonneg_left (C.reward L) (by positivity : (0:ℝ) ≤ i+1)
    have w := mul_le_mul_of_nonneg_right (first_k L i j) hx
    unfold x at *
    linarith only [u,w]
  have g := (div_le_iff₀ p).mp a
  have v := ratio_positive i j
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ v]
  unfold x at g
  linarith only [g]

theorem necessary (C : Calibration i j) (hk : 4 ≤ i+1) (hm : 4 ≤ j+2)
    (hb : b ≤ allowed (i+1) (j+2))
    (h : IID.ratioInf (i+1) (i+j+2) ≤ IID.ratioInf (i+1) (i+j+3)) :
    b + size (i+1) (j+2)/400 +
       (i+1:ℝ)*(j+2:ℝ)*(IID.ratioInf (i+1) (i+j+3)/IID.ratioInf (i+1) (i+j+2)-1)
       < cost (j+2) C.t := by
  rw [IID.original (by omega : i+1 ≤ i+j+2),IID.original (by omega : i+1 ≤ i+j+3)] at h ⊢
  unfold allowed at hb
  linarith only [correction C h, hb, Moment.verified_bound hk hm C]

end
end Prophet58.Margin
