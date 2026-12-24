import Cubic.Affinity
import Cubic.SpecVariance
import Cubic.LowerBasic

/-! Finite expectations and the test kernel A² in the quantitative estimate. -/
noncomputable section
namespace Cubic.Rate
open Finset Matrix
open scoped Matrix

variable {S I : Type*} [Fintype S] [Fintype I]

noncomputable def av (m : S → ℝ) (f : S → ℝ) : ℝ := ∑ i, m i * f i

theorem av_congr (m : S → ℝ) {f g : S → ℝ} (h : ∀ i, f i = g i) :
    av m f = av m g := congrArg (av m) (funext h)

theorem av_le {m f g : S → ℝ} (hm : ∀ i, 0 ≤ m i) (h : ∀ i, f i ≤ g i) :
    av m f ≤ av m g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i)

theorem av_nn {m f : S → ℝ} (hm : ∀ i, 0 ≤ m i) (h : ∀ i, 0 ≤ f i) :
    0 ≤ av m f := sum_nonneg fun i _ => mul_nonneg (hm i) (h i)

theorem av_const {m : S → ℝ} (hm : ∑ i, m i = 1) (u : ℝ) :
    av m (fun _ => u) = u := by rw [av,← sum_mul,hm,one_mul]

theorem av_add (m f g : S → ℝ) :
    av m (fun i => f i + g i) = av m f + av m g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (m f g : S → ℝ) :
    av m (fun i => f i - g i) = av m f - av m g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_mul (m : S → ℝ) (u : ℝ) (f : S → ℝ) :
    av m (fun i => u * f i) = u * av m f := by
  simp only [av,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_right (m f : S → ℝ) (u : ℝ) :
    av m (fun i => f i * u) = av m f * u := by
  simp only [av,sum_mul,mul_assoc]

theorem av_comm (m : S → ℝ) (p : I → ℝ) (f : S → I → ℝ) :
    av m (fun i => av p (f i)) = av p (fun j => av m (fun i => f i j)) := by
  simp only [av,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem av_sq {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1) (f : S → ℝ) :
    av m f ^ 2 ≤ av m (fun i => f i ^ 2) := by
  have h : av m f ^ 2 ≤ (∑ i, m i) * (∑ i, m i * f i ^ 2) :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun i _ => hm i)
      (fun i _ => mul_nonneg (hm i) (sq_nonneg _)) (fun i _ => by ring)
  rw [hp,one_mul] at h
  exact h

variable {W : Matrix S S ℝ} {μ : S → ℝ}

noncomputable def gram (W : Matrix S S ℝ) (μ : S → ℝ) (i j : S) :=
  ∑ k, μ k * W i k * W j k

noncomputable def test (W : Matrix S S ℝ) (μ : S → ℝ) := gram (centered W) μ

noncomputable def fourth (W : Matrix S S ℝ) (μ : S → ℝ) :=
  av μ (fun i => av μ (fun j => test W μ i j ^ 2))

theorem gram_av (W : Matrix S S ℝ) (μ : S → ℝ) (i j : S) :
    gram W μ i j = av μ (fun k => W i k * W j k) := by simp only [av,gram,mul_assoc]

theorem test_av (W : Matrix S S ℝ) (μ : S → ℝ) (i j : S) :
    test W μ i j = av μ (fun k => centered W i k * centered W j k) :=
  gram_av _ _ _ _

theorem sym (h : Normal W μ) (i j : S) : centered W i j = centered W j i := by
  simp only [centered,of_apply,h.symm i j]

theorem row (h : Normal W μ) (i : S) : av μ (W i) = 1 := h.row i

theorem row_zero (h : Normal W μ) (i : S) : av μ (centered W i) = 0 := by
  change av μ (fun j => 1 - W i j) = 0
  rw [av_sub,av_const h.prob,row h,sub_self]

theorem test_zero (h : Normal W μ) (i : S) : av μ (test W μ i) = 0 := by
  change av μ (fun j => test W μ i j) = 0
  simp only [test_av]
  rw [av_comm]
  simp only [av_mul]
  have hcol (k : S) : av μ (fun j => centered W j k) = 0 :=
    (av_congr μ fun j => sym h j k).trans (row_zero h k)
  simp only [hcol,mul_zero,av_const h.prob]

theorem gram_eq (h : Normal W μ) (i j : S) : gram W μ i j = 1 + test W μ i j := by
  have he : test W μ i j =
      (∑ k, μ k) - (∑ k, μ k * W i k) - (∑ k, μ k * W j k) + gram W μ i j := by
    simp only [test,gram,centered,of_apply,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [he,h.prob,h.row,h.row]
  ring

theorem entry (h : Normal W μ) (i j : S) : |centered W i j| ≤ 1 := by
  classical
  have hp : Spec.QuadPos (centered W) := h.psd
  have ht : (centered W)ᵀ = centered W := Matrix.ext fun x y => sym h y x
  have hd (x : S) : centered W x x ≤ 1 := sub_le_self _ (h.nonneg x x)
  have hh := Spec.entry_sq_le hp ht hd i j
  rw [abs_le]
  constructor <;> nlinarith only [hh]

theorem W_le (h : Normal W μ) (i j : S) : W i j ≤ 2 := by
  have hl : -1 ≤ 1 - W i j := (abs_le.mp (entry h i j)).1
  linarith only [hl]

theorem test_abs (h : Normal W μ) (i j : S) : |test W μ i j| ≤ 1 := by
  rw [test_av,av]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h.prob.le)
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_of_nonneg (h.mass k),abs_mul]
  exact mul_le_of_le_one_right (h.mass k) (mul_le_one₀ (entry h i k) (abs_nonneg _) (entry h j k))

theorem fourth_range (h : Normal W μ) : 0 ≤ fourth W μ ∧ fourth W μ ≤ 1 := by
  refine ⟨av_nn h.mass fun _ => av_nn h.mass fun _ => sq_nonneg _,?_⟩
  refine le_trans (av_le h.mass fun i => ?_) (av_const h.prob 1).le
  refine le_trans (av_le h.mass fun j => ?_) (av_const h.prob 1).le
  nlinarith only [test_abs h i j,sq_abs (test W μ i j),abs_nonneg (test W μ i j)]

end Cubic.Rate
