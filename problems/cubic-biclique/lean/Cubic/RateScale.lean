import Cubic.RateMean
import Cubic.NormScale
import Cubic.BicGraph

/-! The normalizing scalar equals the maximum on the positive ℓ^(3/2) sphere,
including when zero rows are retained. -/
noncomputable section
namespace Cubic
open Finset
variable {S : Type*} [Fintype S]

def scaleValues (H : Matrix S S ℝ) : Set ℝ :=
  {r | ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i ^ (3 / 2 : ℝ)) = 1 ∧
    r = ∑ i, x i * ∑ j, H i j * x j}

noncomputable def cubicScale (H : Matrix S S ℝ) : ℝ := sSup (scaleValues H)

noncomputable def kappa (H : Matrix S S ℝ) : ℝ := Z K33 H / cubicScale H ^ 9

namespace Rate
variable {H W : Matrix S S ℝ} {μ a : S → ℝ} {c : ℝ}

private theorem form_le (h : Normal W μ) (f : S → ℝ) :
    (∑ i, f i * ∑ j, W i j * f j) ≤ (∑ i, f i) ^ 2 := by
  have hp := h.psd f
  simp only [centered,Matrix.of_apply,sub_mul,one_mul,sum_sub_distrib,
    mul_sub,← sum_mul] at hp
  rw [pow_two]
  linarith only [hp]

private theorem young {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    3 * (x * a) ≤ 2 * x ^ (3 / 2 : ℝ) + a ^ 3 := by
  let y := Real.sqrt x
  have h₀ : 0 ≤ y := Real.sqrt_nonneg _
  have h₂ : y ^ 2 = x := Real.sq_sqrt hx
  have h₃ : y ^ 3 = x ^ (3 / 2 : ℝ) := by
    rw [show y = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x,
      ← Real.rpow_mul_natCast hx,show (1/2 : ℝ) * ↑(3 : ℕ) = 3/2 by norm_num]
  rw [← h₃,← h₂]
  linarith only [mul_nonneg (sq_nonneg (y - a)) (show 0 ≤ 2*y+a by linarith only [h₀,ha])]

theorem attained (h : Normal W (fun i => a i ^ 3)) (hc : 0 < c) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i j, H i j = c * a i * a j * W i j) : IsGreatest (scaleValues H) c := by
  have he (x : S → ℝ) :
      (∑ i, x i * ∑ j, H i j * x j) =
        c * ∑ i, (x i * a i) * ∑ j, W i j * (x j * a j) := by
    simp only [hf,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  constructor
  · refine ⟨fun i => a i ^ 2,fun _ => sq_nonneg _,?_,?_⟩
    · have h₃ (i : S) : (a i ^ 2) ^ (3 / 2 : ℝ) = a i ^ 3 := by
        rw [← Real.rpow_natCast_mul (ha i),
          show (↑(2 : ℕ) : ℝ) * (3 / 2) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]
      simp only [h₃,h.prob]
    · rw [he]
      have hr (i : S) : (∑ j, W i j * a j ^ 3) = 1 := by
        simpa only [mul_comm (W i _)] using h.row i
      simp only [← pow_succ,hr,mul_one,h.prob]
  · rintro r ⟨x,hx,hm,rfl⟩
    have h₁ : (∑ i, x i * a i) ≤ 1 := by
      have hu := sum_le_sum (s := univ) (fun i _ => young (hx i) (ha i))
      rw [← mul_sum,sum_add_distrib,← mul_sum,hm,h.prob] at hu
      linarith only [hu]
    have h₀ : 0 ≤ ∑ i, x i * a i := sum_nonneg fun i _ => mul_nonneg (hx i) (ha i)
    rw [he]
    exact mul_le_of_le_one_right hc.le ((form_le h (fun i => x i * a i)).trans
      (pow_le_one₀ h₀ h₁))

theorem scalar_id (h : Normal W (fun i => a i ^ 3)) (hc : 0 < c) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i j, H i j = c * a i * a j * W i j) :
    cubicScale H = c ∧ kappa H = K W (fun i => a i ^ 3) := by
  have he : cubicScale H = c := (attained h hc ha hf).csSup_eq
  refine ⟨he,?_⟩
  rw [kappa,he,Z_K33,K_scale hf]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 9 hc.ne')

end Rate
end Cubic
