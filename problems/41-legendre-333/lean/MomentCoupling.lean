import Legendre
import Mathlib.Data.Real.Basic

/-!
The block positivity comparison in the degree-four test. The real numbers
'a' and 'b' are means of the pure parts. Their translation averages are
'u' and 'v'. The bounds on 'p' and 'q' express contraction under averaging.
The Fourier decomposition and the interpretation of the blocks are separate.
-/

namespace Legendre.Moment

open Finset

variable {I J : Type} [Fintype I]

def mean (w f : I → ℝ) : ℝ := ∑ i, w i * f i
def prodMean (w f g : I → ℝ) : ℝ := ∑ i, w i * (f i * g i)

theorem dispersion (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : (mean w f)^2 ≤ prodMean w f f := by
  let a := mean w f
  have nz : 0 ≤ ∑ i, w i * (f i - a)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : (∑ i, w i * (f i - a)^2) =
      prodMean w f f - (2*a) * mean w f + (∑ i, w i) * a^2 := by
    unfold prodMean mean
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e,hw1] at nz
  dsimp [a] at nz
  linarith

theorem pure (w u v : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (p q : ℝ)
    (hp : prodMean w u u ≤ p) (hq : prodMean w v v ≤ q) :
    (mean w u + mean w v)^2 ≤
      p + q + 2*(2 * mean w u * mean w v - prodMean w u v) := by
  have d := dispersion w (fun i => u i - v i) hw hw1
  have m : mean w (fun i => u i - v i) = mean w u - mean w v := by
    simp only [mean, mul_sub, sum_sub_distrib]
  have e : prodMean w (fun i => u i - v i) (fun i => u i - v i) =
      prodMean w u u + prodMean w v v - 2*prodMean w u v := by
    unfold prodMean
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [m,e] at d
  linarith

theorem mixed (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ℝ) (hf : prodMean w f f ≤ 2*M^2)
    (hg : prodMean w g g ≤ 2*M^2) :
    0 ≤ 2*M^2 - prodMean w f g := by
  have le : 2*prodMean w f g ≤ prodMean w f f + prodMean w g g := by
    unfold prodMean
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith [mul_nonneg (hw i) (sq_nonneg (f i - g i))]
  linarith

theorem block_criterion (w : I → ℝ) (P : J → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (M : ℝ) :
    (∀ j, prodMean w (P j) (P j) ≤ 2*M^2) ↔
    ∀ (u v : I → ℝ) (p q : ℝ), prodMean w u u ≤ p → prodMean w v v ≤ q →
      ∀ (j k : J) (t : ℝ), 0 ≤ t →
      0 ≤ (p+q+2*(2*mean w u*mean w v-prodMean w u v)) +
        t*(2*M^2 - prodMean w (P j) (P k)) := by
  constructor
  · intro h u v p q hp hq j k t ht
    exact add_nonneg ((sq_nonneg _).trans (pure w u v hw hw1 p q hp hq))
      (mul_nonneg ht (mixed w (P j) (P k) hw M (h j) (h k)))
  · intro h j
    have z : prodMean w (fun _ => 0) (fun _ => 0) ≤ 0 := by simp [prodMean]
    have r := h (fun _ => 0) (fun _ => 0) 0 0 z z j j 1 (by norm_num)
    simp [mean, prodMean] at r
    unfold prodMean
    linarith

/-- The quadratic bound extends to a sum over frequency pairs, with
arbitrary nonnegative squared Fourier coefficients. -/
theorem gram [Fintype J] (w : I → ℝ) (P : J → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (M : ℝ)
    (h : ∀ j, prodMean w (P j) (P j) ≤ 2*M^2)
    (u v : I → ℝ) (p q : ℝ) (hp : prodMean w u u ≤ p) (hq : prodMean w v v ≤ q)
    (t : J → J → ℝ) (ht : ∀ j k, 0 ≤ t j k) :
    (mean w u + mean w v)^2 ≤
      (p+q+2*(2*mean w u*mean w v-prodMean w u v)) +
       ∑ j, ∑ k, t j k * (2*M^2 - prodMean w (P j) (P k)) := by
  apply (pure w u v hw hw1 p q hp hq).trans
  apply le_add_of_nonneg_right
  exact sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (ht j k) (mixed w (P j) (P k) hw M (h j) (h k))

/-- A null square has zero pairing with every vector in a positive
quadratic form. Here t is the coefficient of the null vector. -/
theorem null_cross (u v : ℝ) (positive : ∀ t : ℝ, 0 ≤ u + 2*t*v) :
    v = 0 := by
  by_contra hv
  have hx : (-(u+1) / v) * v = -(u+1) := div_mul_cancel₀ _ hv
  have h := positive ((-(u+1)/v)/2)
  linarith

/-- If two squared measurements sum to 668 on a filter, there is
no positive complementary block when the first measurement on two
equally weighted labels already totals more than 1336. -/
theorem separated (p q y : ℝ) (large : 1336 < p+q)
    (sum_rule : p+q+y = 668*2) (positive : 0 ≤ y) : False := by
  linarith

end Legendre.Moment
