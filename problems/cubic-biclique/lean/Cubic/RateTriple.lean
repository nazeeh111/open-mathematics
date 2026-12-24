import Cubic.RateMean

/-! Moments of a triple with a common neighbour, before and after tilting. -/
noncomputable section
namespace Cubic.Rate
open Finset

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

noncomputable def law (μ : S → ℝ) (p : Fin 3 → S) := ∏ i, μ (p i)

noncomputable def feature (W : Matrix S S ℝ) (p : Fin 3 → S) (x : S) :=
  ∏ i, W (p i) x

noncomputable def common (W : Matrix S S ℝ) (μ : S → ℝ) (p : Fin 3 → S) :=
  av μ (feature W p)

theorem law_nn (h : Normal W μ) (p : Fin 3 → S) : 0 ≤ law μ p :=
  prod_nonneg fun _ _ => h.mass _

theorem feature_nn (h : Normal W μ) (p : Fin 3 → S) (x : S) : 0 ≤ feature W p x :=
  prod_nonneg fun _ _ => h.nonneg _ _

theorem common_nn (h : Normal W μ) (p : Fin 3 → S) : 0 ≤ common W μ p :=
  av_nn h.mass (feature_nn h p)

private lemma heads (m f : S → ℝ) (hm : ∑ i, m i = 1) :
    av (law m) (fun p => f (p 0)) = av m f := by
  unfold av
  rw [← (Fin.consEquiv (fun _ : Fin (2+1) => S)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [law,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have h : ∑ p : Fin 2 → S, ∏ j, m (p j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 2) (x : S) => m x)]
    simp [hm]
  simp only [Fin.prod_univ_succ] at h
  rw [← sum_mul,← mul_sum,h,mul_one]

theorem law_prob (h : Normal W μ) : ∑ p, law μ p = 1 := by
  simpa only [av,mul_one,h.prob] using heads μ (fun _ => 1) h.prob

theorem head_mean (h : Normal W μ) (f : S → ℝ) :
    av (law μ) (fun p => f (p 0)) = av μ f := heads μ f h.prob

theorem feature_head (h : Normal W μ) (x : S) (f : S → ℝ) :
    av (law μ) (fun p => feature W p x * f (p 0)) = av μ (fun i => W i x * f i) := by
  have ht : ∑ i, μ i * W i x = 1 := by
    simpa only [h.symm x] using h.row x
  have e := heads (fun i => μ i * W i x) f ht
  simpa only [av,law,prod_mul_distrib,feature,mul_assoc] using e

theorem common_head (h : Normal W μ) (f : S → ℝ) :
    av (law μ) (fun p => common W μ p * f (p 0)) = av μ f := by
  simp only [common,← av_right μ]
  rw [av_comm]
  simp only [feature_head h]
  rw [av_comm]
  simp only [av_right,row h,one_mul]

theorem common_mean (h : Normal W μ) : av (law μ) (common W μ) = 1 := by
  simpa only [mul_one,av_const h.prob] using common_head h (fun _ => 1)

theorem common_le (h : Normal W μ) (p : Fin 3 → S) : common W μ p ≤ 4 := by
  calc
    _ ≤ av μ (fun i => 4 * W (p 0) i) := by
      apply av_le h.mass
      intro i
      simp only [feature,Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one]
      rw [mul_comm 4]
      apply mul_le_mul_of_nonneg_left _ (h.nonneg _ _)
      exact (mul_le_mul (W_le h _ i) (W_le h _ i) (h.nonneg _ i) (by norm_num)).trans
        (by norm_num)
    _ = 4 := by rw [av_mul,row h,mul_one]

theorem common_moment (r : ℕ) :
    av (law μ) (fun p => common W μ p ^ r) = bic W μ μ 3 r := rfl

theorem third (W : Matrix S S ℝ) (μ : S → ℝ) :
    av (law μ) (fun p => common W μ p ^ 3) = K W μ := rfl

theorem second (h : Normal W μ) :
    av (law μ) (fun p => common W μ p ^ 2) ≤ 1 + 4 * fourth W μ := by
  rw [common_moment,bic_swap h.symm,bic_succ_left W μ μ 1 3]
  simp only [bic_one_left,tilt]
  change av μ (fun i => av μ (fun j => gram W μ i j ^ 3)) ≤ _
  calc
    _ ≤ av μ (fun i => av μ (fun j =>
          1 + 3 * test W μ i j + 4 * test W μ i j ^ 2)) := by
      refine av_le h.mass fun i => av_le h.mass fun j => ?_
      rw [gram_eq h]
      nlinarith only [mul_nonneg (sq_nonneg (test W μ i j)) (sub_nonneg.mpr
        ((abs_le.mp (test_abs h i j)).2))]
    _ = _ := by
      simp only [av_add,av_mul,av_const h.prob,test_zero h,mul_zero,add_zero,fourth]

theorem variance (h : Normal W μ) :
    av (law μ) (fun p => (common W μ p - 1) ^ 2) ≤ 4 * fourth W μ := by
  have he (x : ℝ) : (x - 1) ^ 2 = x ^ 2 - 2 * x + 1 := by ring
  simp only [he,av_add,av_sub,av_mul,av_const (law_prob h),common_mean h]
  linarith only [second h]

theorem K_bounds (h : Normal W μ) : K W μ ≤ 16 ∧ K W μ ≤ 1 + 24 * fourth W μ := by
  rw [← third]
  constructor
  · calc
      _ ≤ av (law μ) (fun p => 16 * common W μ p) := by
        apply av_le (law_nn h)
        intro p
        have h₀ := common_nn h p
        have h₁ := common_le h p
        have h₂ : common W μ p ^ 2 ≤ 16 := by nlinarith only [h₀,h₁]
        linarith only [mul_le_mul_of_nonneg_right h₂ h₀]
      _ = _ := by rw [av_mul,common_mean h,mul_one]
  · calc
      _ ≤ av (law μ) (fun p => 3 * common W μ p - 2 + 6 * (common W μ p - 1) ^ 2) := by
        apply av_le (law_nn h)
        intro p
        linarith only [mul_nonneg (sub_nonneg.mpr (common_le h p))
          (sq_nonneg (common W μ p - 1))]
      _ ≤ _ := by
        simp only [av_add,av_sub,av_mul,av_const (law_prob h),common_mean h]
        linarith only [variance h]

end Cubic.Rate
