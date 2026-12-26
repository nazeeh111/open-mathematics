import Prophet58.SkewMoments
import Prophet58.SkewVariation

/-! Elementary bounds for the signed coefficients of the two moves. -/
namespace Prophet58.Skew
noncomputable section
open Set
variable {p c g : ℝ}

theorem two_side (p : ℝ) : |2*p-1| ≤ 1-2*p*(1-p) := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg p,sq_nonneg (1-p)]

theorem bound_s (p : ℝ) (hc : 0 ≤ c) (hg : g ≤ 1) :
    |sCoef p c g| ≤ 1-2*p*(1-p)+3*c*(1-g) := by
  have a := sub_nonneg.mpr hg
  unfold sCoef
  refine (abs_sub _ _).trans (add_le_add (two_side p) ?_)
  exact (abs_of_nonneg (by positivity)).le

theorem bound_t (hp : 0 ≤ p) (hc : 0 < c) (hu : c ≤ 1)
    (hg : g ∈ Icc (0:ℝ) 1) : |tCoef p c g| ≤ 1+2*p := by
  rw [show tCoef p c g=signed c g+2*p*g by unfold tCoef signed;ring]
  have l := hg.1
  refine (abs_add_le _ _).trans (add_le_add (signed_bound hc hu hg) ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*p*g)]
  exact mul_le_of_le_one_right (by positivity) hg.2

theorem bound_j (hp : p ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hg : g ∈ Icc (0:ℝ) 1) :
    |jCoef p c g| ≤ 1-p*g+3*c*(1-g)*(1+(1-2*p)*g) := by
  have p₀ := hp.1
  have pg := mul_le_of_le_one_left hg.1 hp.2
  have q := sub_nonneg.mpr hp.2
  have g₀ := hg.1
  have g₁ := sub_nonneg.mpr hg.2
  have n : 0 ≤ 1+(1-2*p)*g := by linarith only [pg,hg.2]
  unfold jCoef
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg (sq_nonneg p) g₁,
      mul_nonneg g₁ (show 0 ≤ (1:ℝ) by norm_num),mul_nonneg g₀ q,
      mul_nonneg g₀ (mul_nonneg p₀ q)]
  linarith only [mul_nonneg g₁ (sub_nonneg.mpr (show p^2 ≤ 1 from pow_le_one₀ hp.1 hp.2)),
    mul_nonneg g₀ (sq_nonneg (1-p))]

theorem bound_mix (hp : p ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) (c : ℝ) :
    |p*yCoef p g-c*zCoef p g| ≤
      (2*max p c-p-c)*zCoef p g+p*(1-g)*(1-p*(1-g)) := by
  have p₀ := hp.1
  have q := sub_nonneg.mpr hp.2
  have g₁ := sub_nonneg.mpr hg.2
  have n : 0 ≤ zCoef p g := by
    unfold zCoef
    linarith only [q,mul_nonneg p₀ (sq_nonneg (1-g))]
  have m : |1-p*(1+g)| ≤ 1-p*(1-g) := by
    rw [abs_le]
    constructor <;> linarith only [q,mul_nonneg p₀ hg.1]
  have e : |p-c| = 2*max p c-p-c := by
    rcases le_total c p with a|a
    · rw [max_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]
      ring
    rw [max_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]
    ring
  rw [show p*yCoef p g-c*zCoef p g =
      (p-c)*zCoef p g-p*(1-g)*(1-p*(1+g)) by unfold yCoef zCoef;ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg n,e,abs_mul,abs_of_nonneg (mul_nonneg p₀ g₁)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left m (mul_nonneg p₀ g₁))

end
end Prophet58.Skew
