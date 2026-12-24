import Cubic.RateTriple
import Mathlib.Data.Matrix.Notation

/-! Centring the Gram representation and bounding its entries. -/
noncomputable section
namespace Cubic.Rate
open Finset Pair Stability

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

theorem K_pos (h : Normal W μ) : 0 < K W μ := by
  classical
  exact zero_lt_one.trans_le (one_le_K h)

noncomputable def deviation (W : Matrix S S ℝ) (μ : S → ℝ) (p : Fin 3 → S) (x : S) :=
  feature W p x - common W μ p * marginal W μ x

noncomputable def cov (W : Matrix S S ℝ) (μ : S → ℝ) (x y : S) :=
  joint W μ x y - K W μ * (marginal W μ x * marginal W μ y)

theorem common_joint (h : Normal W μ) (x y : S) :
    av (law μ) (fun p => common W μ p * feature W p x * feature W p y) =
      joint W μ x y := by
  unfold av joint bic
  refine sum_congr rfl fun p _ => ?_
  have he (x : S) : feature W p x = ∏ i, W x (p i) :=
    prod_congr rfl fun i _ => h.symm _ _
  dsimp only [common]
  rw [he x,he y]
  simp only [av,tilt,prod_mul_distrib,pow_one,law,feature]
  ring

theorem common_outer (h : Normal W μ) (x : S) :
    av (law μ) (fun p => common W μ p ^ 2 * feature W p x) = outer W μ x := by
  rw [← joint_mean h]
  change _ = av μ (joint W μ x)
  change _ = av μ (fun y => joint W μ x y)
  simp only [← common_joint h]
  rw [av_comm]
  refine av_congr _ fun p => ?_
  rw [av_mul]
  change _ = _ * common W μ p
  ring

theorem centered_joint (h : Normal W μ) (x y : S) :
    av (law μ) (fun p => common W μ p * (deviation W μ p x * deviation W μ p y)) =
      cov W μ x y := by
  let b := marginal W μ
  have hb (i : S) : outer W μ i = K W μ * b i :=
    (mul_div_cancel₀ _ (K_pos h).ne').symm
  calc
    _ = av (law μ) (fun p =>
        common W μ p * feature W p x * feature W p y -
        common W μ p ^ 2 * feature W p x * b y -
        common W μ p ^ 2 * feature W p y * b x +
        common W μ p ^ 3 * (b x * b y)) :=
      av_congr _ fun p => by unfold deviation b; ring
    _ = _ := by
      simp only [av_add,av_sub,av_right,common_joint h,common_outer h,third,cov,hb]
      unfold b
      ring

private theorem joint_sum (h : Normal W μ) (x y : S) :
    joint W μ x y = av μ (fun z => common W μ ![x,y,z] ^ 3) := by
  rw [joint,bic_swap h.symm,bic_one_left]
  apply sum_congr rfl
  intro z _
  congr 2
  unfold common av
  refine sum_congr rfl fun i _ => ?_
  simp [tilt,feature,Fin.prod_univ_succ,mul_assoc]

theorem joint_le (h : Normal W μ) (x y : S) :
    joint W μ x y ≤ 16 * (1 + test W μ x y) := by
  rw [joint_sum h,← gram_eq h]
  calc
    _ ≤ av μ (fun z => 16 * common W μ ![x,y,z]) := by
      apply av_le h.mass
      intro z
      have hp := common_nn h ![x,y,z]
      have hl := common_le h ![x,y,z]
      have hn : common W μ ![x,y,z] ^ 2 ≤ 16 := by nlinarith only [hp,hl]
      linarith only [mul_le_mul_of_nonneg_right hn hp]
    _ = _ := by
      rw [av_mul]
      congr 1
      simp only [common]
      rw [av_comm,gram_av]
      refine av_congr _ fun i => ?_
      have hh : av μ (fun z => W z i) = 1 :=
        (av_congr μ fun z => h.symm z i).trans (row h i)
      simp [feature,Fin.prod_univ_succ,av_mul,hh]

theorem joint_bound (h : Normal W μ) (x y : S) : joint W μ x y ≤ 32 := by
  linarith only [joint_le h x y,(abs_le.mp (test_abs h x y)).2]

theorem outer_bound (h : Normal W μ) (x : S) : outer W μ x ≤ 16 := by
  rw [← joint_mean h]
  change av μ (joint W μ x) ≤ _
  refine (av_le h.mass (joint_le h x)).trans_eq ?_
  rw [av_mul,av_add,av_const h.prob,test_zero h]
  norm_num

end Cubic.Rate
