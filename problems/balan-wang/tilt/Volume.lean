import ProjectionBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Finite probability and scaling inequalities for real measurement designs.
The probabilities and membership indicators are inputs. The paper proves the
Cauchy--Binet identities and the geometric consequences for subspaces. -/

noncomputable section
namespace CriticalFrames.Volume
open Finset Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A log likelihood which is affine in the inclusion indicators has the
same average under any two laws with the same inclusion probabilities. -/
theorem affine_mean (p ν : ι → ℝ) (g : ι → κ → ℝ) (c : κ → ℝ) (b : ℝ)
    (hp : ∑ i, p i = 1) (hν : ∑ i, ν i = 1)
    (h : ∀ j, ∑ i, p i * g i j = ∑ i, ν i * g i j) :
    ∑ i, p i * (b + ∑ j, g i j * c j) =
    ∑ i, ν i * (b + ∑ j, g i j * c j) := by
  have expand (v : ι → ℝ) :
      ∑ i, v i * (b + ∑ j, g i j * c j) =
      (∑ i, v i) * b + ∑ j, (∑ i, v i * g i j) * c j := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, ← mul_assoc]
    rw [sum_comm (s := univ) (t := univ) (f := fun (i : ι) (j : κ) => v i * g i j * c j)]
  rw [expand, expand, hp, hν]
  simp only [h]

theorem tangent_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x / y - 1) := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

/-- Weighted arithmetic-geometric mean in logarithmic form. -/
theorem mean_log (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i)
    (hone : ∑ i, w i = 1) (x : ℝ) (hx : 0 < x) (he : ∑ i, w i * a i = x) :
    ∑ i, w i * log (a i) ≤ log x := by
  calc
    _ ≤ ∑ i, w i * (log x + (a i / x - 1)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tangent_log (ha i) hx) (hw i)
    _ = log x := by
      simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
        div_eq_mul_inv, ← mul_assoc, ← sum_mul, hone, he, mul_inv_cancel₀ hx.ne', one_mul,
        sub_self, add_zero]

/-- Multiplicative certificate. The affinity is a weighted average of
the square roots of the likelihood ratios. -/
theorem affinity (p ν x y r : ι → ℝ) (t u a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hν : ∀ i, 0 ≤ ν i)
    (sp : ∑ i, p i = 1) (sν : ∑ i, ν i = 1)
    (hx : ∀ i, 0 < x i) (hr : ∀ i, 0 < r i)
    (ht : 0 < t) (hu : 0 < u) (ha : 0 < a)
    (hm : ∀ i, t ≤ y i) (hxy : ∀ i, y i = x i * (r i)^2)
    (heq : ∑ i, ν i * log (r i) = ∑ i, p i * log (r i))
    (huν : ∑ i, ν i * log (x i) ≤ log u)
    (hc : ∑ i, p i * r i = a) : t ≤ u * a^2 := by
  have e : ∀ i, log (y i) = log (x i) + 2 * log (r i) := by
    intro i
    rw [hxy, log_mul (hx i).ne' (pow_ne_zero 2 (hr i).ne'), log_pow]
    norm_num
  have f : log t ≤ ∑ i, ν i * log (y i) := by
    calc
      _ = ∑ i, ν i * log t := by rw [← sum_mul, sν, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (log_le_log ht (hm i)) (hν i)
  have g : ∑ i, ν i * log (y i) =
      (∑ i, ν i * log (x i)) + 2 * ∑ i, p i * log (r i) := by
    rw [← heq]
    simp only [e, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)
  rw [g] at f
  apply (log_le_log_iff ht (mul_pos hu (pow_pos ha 2))).mp
  rw [log_mul hu.ne' (pow_ne_zero 2 ha.ne'), log_pow]
  norm_num
  linarith only [f,huν,mean_log p r hp hr sp a ha hc]

/-- If a candidate dominates every paired replacement, it is absent
from the corresponding exclusive part of the minimum-block law. -/
theorem weight_ratio [Nonempty ι]
    (a b p q ν μ : ι → ℝ) (s t K : ℝ)
    (ht : 0 < t)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hp : ∀ i, p i = (s * a i)^2) (hq : ∀ i, q i = (t * b i)^2)
    (hc : ∀ i, b i ≤ K * a i)
    (hs : ∀ i, q i < p i → ν i = 0)
    (hμ : ∀ i, 0 ≤ μ i)
    (he : (∑ i, p i) - (∑ i, q i) = (∑ i, ν i) - ∑ i, μ i) :
    s ≤ K * t := by
  by_contra! h
  have strict (i : ι) : q i < p i := by
    have e : t * b i < s * a i := calc
      _ ≤ t * (K * a i) := mul_le_mul_of_nonneg_left (hc i) ht.le
      _ = (K * t) * a i := by ring
      _ < _ := mul_lt_mul_of_pos_right h (ha i)
    rw [hp, hq]
    nlinarith [mul_pos ht (hb i)]
  have hpos : ∑ i, q i < ∑ i, p i :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => strict i)
  have hn : ∑ i, ν i = 0 := sum_eq_zero (fun i _ => hs i (strict i))
  have hm : 0 ≤ ∑ i, μ i := sum_nonneg (fun i _ => hμ i)
  linarith only [hpos,hn,hm,he]

theorem square_loss {s v K : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (hb : s * K ≤ 1) (ht : s ≤ v * K) : s^2 ≤ v := by
  apply le_of_mul_le_mul_right _ hK
  nlinarith only [mul_le_mul_of_nonneg_left hb hs,ht]

/-- Layer comparisons for the two groups in the construction. -/
theorem layers (x y z last d L C K D a : ℝ) (ha : 0 ≤ a)
    (h1 : L + d - C ≤ y - x) (h2 : L - d - C ≤ y - z)
    (h3 : a * (L - d) - C ≤ y - last)
    (hx : y - x ≤ K) (hz : y - z ≤ K) (hl : y - last ≤ D) :
    L - C ≤ K ∧ 2 * a * L - (a + 1)*C ≤ a*K + D := by
  constructor
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_left (h1.trans hx) ha,h3,hl]

theorem log_budget {u v z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : log v = log u + z) (hz : z < 1) : v ≤ u / (1-z) := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne',he] at h
  rw [le_div_iff₀ (by linarith : 0 < 1-z)]
  have hh : 1-z ≤ u/v := by linarith only [h]
  rw [le_div_iff₀ hv] at hh
  rwa [mul_comm]

/-- Quantitative choice of an upper bound with no real powers. -/
theorem entropy_budget {u v ρ l : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hρ : 0 ≤ ρ) (hlog : -log u ≤ l) (hl : ρ*l < 1)
    (he : log v = (1-ρ)*log u) : v ≤ u / (1-ρ*l) := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne',he] at h
  rw [le_div_iff₀ (by linarith : 0 < 1-ρ*l)]
  have hh : 1-ρ*l ≤ u/v := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hlog hρ]
  rw [le_div_iff₀ hv] at hh
  rwa [mul_comm]

/-- Nonempty exact score interval, with the row-cap perturbation accounted for. -/
theorem cap_upper {a b r s δ : ℝ} (h : b ≤ a+δ)
    (hr : r-δ ≤ s) (hb : 0 ≤ b) (hrp : 0 < r-δ) :
    b/s ≤ (a+δ)/(r-δ) := by
  rw [div_le_div_iff₀ (hrp.trans_le hr) hrp]
  exact (mul_le_mul_of_nonneg_left hr hb).trans
    (mul_le_mul_of_nonneg_right h (hrp.trans_le hr).le)

/-- Positive difference between two mean squared errors after bounding
the contribution of near-zero measurements in both experiments. -/
theorem noise_comparison (a b r s e f c : ℝ) (ha : |a-r| ≤ e)
    (hb : |b-s| ≤ f) (h : c < s-r-e-f) : c < b-a := by
  linarith only [h,(abs_le.mp ha).2,(abs_le.mp hb).1]

/-- A path floor on the absolute value of a ratio after choosing gains. -/
theorem layer_exponent {a K D L C T : ℝ} (hpos : 0 < a)
    (hl : 2*a*L-(a+1)*C ≤ a*K+D) (hd : D ≤ T) :
    2*L-((a+1)*C+T)/a ≤ K := by
  rw [sub_le_comm,le_div_iff₀ hpos]
  nlinarith only [hl, hd]
end CriticalFrames.Volume
end

#print axioms CriticalFrames.Volume.affine_mean
#print axioms CriticalFrames.Volume.tangent_log
#print axioms CriticalFrames.Volume.mean_log
#print axioms CriticalFrames.Volume.affinity
#print axioms CriticalFrames.Volume.weight_ratio
#print axioms CriticalFrames.Volume.square_loss
#print axioms CriticalFrames.Volume.layers
#print axioms CriticalFrames.Volume.log_budget
#print axioms CriticalFrames.Volume.entropy_budget
#print axioms CriticalFrames.Volume.cap_upper
#print axioms CriticalFrames.Volume.noise_comparison
#print axioms CriticalFrames.Volume.layer_exponent
