import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Real identities and inequalities in the four-choice proof. No numerical
certificate or probability law is a premise of these results.
-/
namespace Prophet58.Four
noncomputable section

def state (m u B t h j : ℝ) := m*u-B-(1-t-h)*j

theorem signed (u d a : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) (h : a+d < 1) :
    let left := max u 0 - min (max u 0) d
    max ((u-d)/(1-d)) 0 = left/(1-d) ∧
    max ((u-d)*(1-a/(1-d))/(1-a)) 0 = left*(1-a/(1-d))/(1-a) := by
  have h₁ : 0 < 1-d := by linarith
  have h₂ : 0 < 1-a := by linarith
  have h₃ : 0 ≤ 1-a/(1-d) :=
    sub_nonneg.mpr ((div_le_iff₀ h₁).mpr (by linarith))
  dsimp only
  rcases le_total u d with hu | hu
  · have h₄ := max_le hu hd
    rw [min_eq_left h₄, sub_self, zero_div, zero_mul, zero_div]
    exact ⟨max_eq_right (div_nonpos_of_nonpos_of_nonneg
             (sub_nonpos.mpr hu) h₁.le),
           max_eq_right (div_nonpos_of_nonpos_of_nonneg
             (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) h₃) h₂.le)⟩
  · rw [max_eq_left (hd.trans hu), min_eq_right hu]
    exact ⟨max_eq_left (div_nonneg (sub_nonneg.mpr hu) h₁.le),
           max_eq_left (div_nonneg
             (mul_nonneg (sub_nonneg.mpr hu) h₃) h₂.le)⟩

theorem coordinate (m u B t h j d a : ℝ)
    (hh : 0 < h) (hd : d < 1) (ha : a < 1) :
    let z := state m u B t h j
    let sel := state m ((u-d)/(1-d)) B (t-h) h (j-1)
    let rej := state m ((u-d)*(1-a/(1-d))/(1-a)) (B-1) (t-h) h j
    sel - z = 1-t-h*j-m*d/(1-d)*(1-u) ∧
    a*(sel-z)+(1-a)*(rej-z) =
      h*(2-j+(1/2-t)*(a/h))+ (1-m*d-(4*h+a)/2) := by
  have h₁ : 0 < 1-d := by linarith
  have h₂ : 0 < 1-a := by linarith
  simp only [state]
  constructor <;> field_simp <;> ring

theorem forced (m u j h : ℝ) (hj : 0 ≤ j) (hh : 0 ≤ h) :
    m*max u 0 - j ≤ max (state m u 0 (j*h) h j) (-j) := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
    apply le_max_of_le_left
    unfold state
    nlinarith [mul_nonneg (sq_nonneg j) hh, mul_nonneg hj hh]
  · rw [max_eq_right hu, mul_zero, zero_sub]
    exact le_max_right _ _

theorem beta_constant (m : ℝ) (hm : 1796 ≤ m) :
    m/(m-1) - 3*(m/(m-1))^2 / (m-2) ≥
      1 - 2/(m+4) - 20/(m+4)^2 := by
  have h₁ : 0 < m-1 := by linarith
  have h₂ : 0 < m-2 := by linarith
  have h₃ : 0 < m+4 := by linarith
  have h₄ : 0 ≤ m^2*(m-156) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h₅ : 0 ≤ m^2*(m-156) + 104*m - 24 := by linarith
  have h₆ : 0 ≤ (m^2*(m-156) + 104*m - 24)/((m-1)^2*(m-2)*(m+4)^2) :=
    div_nonneg h₅ (mul_nonneg (mul_nonneg (sq_nonneg _) h₂.le) (sq_nonneg _))
  apply sub_nonneg.mp
  convert h₆ using 1
  field_simp
  ring

theorem beta_linear (m : ℝ) (hm : 1796 ≤ m) :
    (m+4)*(m/(m-1))^2/(2*m) ≥ 1/2 + 3/(m+4) := by
  have h₀ : 0 < m := by linarith
  have h₁ : 0 < m-1 := by linarith
  have h₂ : 0 < m+4 := by linarith
  have he : 0 ≤ (35*m-10)/(2*(m-1)^2*(m+4)) :=
    div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h₂.le)
  apply sub_nonneg.mp
  convert he using 1
  field_simp
  ring

theorem beta_bound (x h : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    1-(1-x)*(1-2*h-20*h^2+(1/2+3*h)*x)-(4*h+x)/2 ≤
      20*h^2-5*h*x+(1/2+3*h)*x^2 ∧
    0 ≤ 20*h^2-5*h*x+(1/2+3*h)*x^2 := by
  constructor
  · nlinarith [mul_nonneg hx (sq_nonneg h)]
  · nlinarith [sq_nonneg (x-5*h), sq_nonneg h, mul_nonneg hh (sq_nonneg x)]

theorem penalty (j w v b : ℝ) (hl : -(j+6) ≤ b) (hu : b ≤ 31) :
    b*(v-w) ≤ max 0 (max ((j+6)*(w-v)) (31*(v-w))) := by
  apply le_max_of_le_right
  rcases le_total v w with hv | hv
  · apply le_max_of_le_left
    nlinarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hv)]
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hv))

theorem polynomial (x h : ℝ) :
    let U := 4+3*x+x^2+x^3/6
    let V := 12*x+7*x^2+3*x^3/2
    (3*x-x^2/2)*U-V = -x^5/12 ∧
      4+3*(1-4*h)*x+(1-4*h)*(1-3*h)*x^2+
      (1-4*h)*(1-3*h)*(1-2*h)*x^3/6 =
      U-h*V+h^2*(12*x^2+13*x^3/3)-4*h^3*x^3 := by
  dsimp only
  constructor <;> ring

theorem margin {h : ℝ} (hh : h ≤ 1/1800) :
    8/1000 < 60*(89454/100000)*(1117875/1000000) -
        59984012/1000000 - (1132/100)*h - 2/10000 ∧
    (100+200*(89454/100000))*h < (187/1000)*(89/100) := by
  constructor <;> linarith

#print axioms signed
#print axioms coordinate
#print axioms forced
#print axioms beta_constant
#print axioms beta_linear
#print axioms beta_bound
#print axioms penalty
#print axioms polynomial
#print axioms margin
end
end Prophet58.Four
