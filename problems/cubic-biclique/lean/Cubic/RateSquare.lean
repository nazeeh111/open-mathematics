import Cubic.RateInner

/-! Group the cube into four disjoint edges. The interaction between
two such edges is the product of the two cross weights. -/
noncomputable section
namespace Cubic.Rate
open Pair Finset

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Four-cycle sum for a measure and a kernel. -/
noncomputable def square (μ : S → ℝ) (F : S → S → ℝ) :=
  av μ fun p => av μ fun q => av μ fun r => av μ fun t =>
    (F p r * F q r) * (F p t * F q t)

theorem square_lower (hm : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i = 1) (F : S → S → ℝ) :
    av μ (fun p => av μ (F p)) ^ 4 ≤ square μ F := by
  let g (p q : S) := av μ fun r => F p r * F q r
  have hg : av μ (fun p => av μ (g p)) = av μ (fun r => av μ (fun p => F p r) ^ 2) := by
    simp only [g]
    have h (p : S) : av μ (fun q => av μ (fun r => F p r * F q r)) =
        av μ (fun r => F p r * av μ (fun q => F q r)) := by
      rw [av_comm]
      simp only [av_mul]
    simp only [h]
    rw [av_comm]
    simp only [av_right,pow_two]
  have hsq : square μ F = av μ (fun p => av μ (fun q => g p q ^ 2)) := by
    refine av_congr _ fun p => av_congr _ fun q => ?_
    unfold g
    rw [pow_two,av_cross]
  rw [hsq,show (4 : ℕ) = 2 * 2 by decide,pow_mul]
  have h₁ : av μ (fun p => av μ (F p)) ^ 2 ≤ av μ (fun p => av μ (g p)) := by
    rw [hg,av_comm μ μ F]
    exact av_sq hm hp _
  exact (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
    ((av_sq hm hp (fun p => av μ (g p))).trans (av_le hm fun p => av_sq hm hp _))

noncomputable def cross (W : Matrix S S ℝ) (p q : S × S) : ℝ :=
  W p.1 q.2 * W p.2 q.1

private theorem edge (W : Matrix S S ℝ) (μ : S → ℝ) (f : S × S → ℝ) :
    av (weight W μ) f = av μ (fun i => av μ (fun j => W i j * f (i,j))) := by
  unfold av
  rw [Fintype.sum_prod_type]
  simp only [weight,mul_sum,mul_assoc]

theorem edge_mean (h : Normal W μ) :
    av (weight W μ) (fun p => av (weight W μ) (cross W p)) = 1 + fourth W μ := by
  simp only [edge,cross]
  calc
    _ = av μ (fun x => av μ (fun y => av μ (fun z =>
          W x y * W z y * gram W μ x z))) := by
      refine av_congr _ fun x => av_congr _ fun y => ?_
      rw [← av_mul]
      refine av_congr _ fun z => ?_
      rw [gram_av,← av_mul,← av_mul]
      exact av_congr _ fun t => by rw [h.symm y z]; ring
    _ = av μ (fun x => av μ (fun z => gram W μ x z ^ 2)) := by
      refine av_congr _ fun x => ?_
      rw [av_comm]
      refine av_congr _ fun z => ?_
      rw [av_right,← gram_av,pow_two]
    _ = _ := by
      simp only [gram_eq h,add_sq,one_pow,mul_one,av_add,av_mul,
        av_const h.prob,test_zero h,mul_zero,add_zero,fourth]

theorem edge_square (h : Normal W μ) :
    (1 + fourth W μ) ^ 4 ≤ square (weight W μ) (cross W) := by
  rw [← edge_mean h]
  exact square_lower (weight_nonneg h) (weight_mass h) _

end Cubic.Rate
