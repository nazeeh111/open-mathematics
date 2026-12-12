import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Finite algebra of the three-selection comparison. These lemmas handle
arbitrary real inputs with the indicated sign or range restrictions.
-/
namespace Prophet58.Three
noncomputable section

def state (m u B t h j : ℝ) := m*u-B-(1-t-h)*j

theorem coordinate (m u B t h j d α : ℝ)
    (hh : 0 < h) (hd : d < 1) (ha : α < 1) :
    let z := state m u B t h j
    let chi := m*d*(u-d)/((1-d)*(1-α))
    let drift := h*(3/2-j+(1/2-t)*(α/h))
    let err := 1-m*d-(3*h+α)/2
    state m ((u-d)/(1-d)) B (t-h) h (j-1) =
      z + drift + err + (chi-t)*(1-α) ∧
    state m ((u-d)*(1-α/(1-d))/(1-α)) (B-1) (t-h) h j =
      z + drift + err + (chi-t)*(0-α) := by
  have h₁ : 0 < 1-d := by linarith
  have h₂ : 0 < 1-α := by linarith
  simp only [state]
  constructor <;> field_simp <;> ring

theorem forced (m u j h : ℝ) (hj : 0 ≤ j) (hh : 0 ≤ h) :
    m*u - j ≤ state m u 0 (j*h) h j + h*j*(3/2-j) := by
  unfold state
  nlinarith [mul_nonneg hj hh]

theorem beta_coefficient (m : ℝ) (hm : 8997 ≤ m) :
    m/(m-1) - 5*(m/(m-1))^2 / (2*(m-2)) ≥
      1 - 3/(2*(m+3)) - 14/(m+3)^2 := by
  have h₁ : 0 < m-1 := by linarith
  have h₂ : 0 < m-2 := by linarith
  have h₃ : 0 < m+3 := by linarith
  have h₄ : 0 ≤ m^2*(m-192) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h₅ : 0 ≤ m^2*(m-192) + 149*m - 38 := by linarith
  have h₆ : 0 ≤ (m^2*(m-192) + 149*m - 38)/(2*(m-1)^2*(m-2)*(m+3)^2) :=
    div_nonneg h₅ (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) h₂.le) (sq_nonneg _))
  apply sub_nonneg.mp
  convert h₆ using 1
  field_simp
  ring

theorem beta_product (a x h : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    1 - (a+x)/2 - 14*h^2 - x^2/2 ≤
       (1-x)*(1-a/2-14*h^2+x/2) := by
  nlinarith [mul_nonneg ha hx, mul_nonneg hx (sq_nonneg h)]

theorem expected_positive {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (v : ℝ) :
    p*max (v*(1-p)) 0 + (1-p)*max (v*(0-p)) 0 = p*(1-p)*|v| := by
  have hb : 0 ≤ 1-p := sub_nonneg.mpr hp1
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, max_eq_left (mul_nonneg h hb),
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos h (by linarith))]
    ring
  · rw [abs_of_nonpos h, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hb),
        max_eq_left (mul_nonneg_of_nonpos_of_nonpos h (by linarith))]
    ring

/-- A convex combination with less weight on the second term.
Used once in space at a crossed knot and once in time at a crossed step. -/
theorem mixture {x y v w a b : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1)
    (ha : v ≤ a) (hb : w ≤ a) (hc : w ≤ b) :
    (1-x)*v + x*w ≤ (1-y)*a + y*b := by
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hyx),
    mul_le_mul_of_nonneg_left hc hy]

theorem crossed {θ h step : ℝ} (hh : 0 < h) (hs : h ≤ step) (ht : 0 ≤ θ)
    (ht1 : θ ≤ 1) :
    max 0 ((h-(1-θ)*step)/h) ≤ θ := by
  apply max_le ht
  apply (div_le_iff₀ hh).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht1)]

theorem paid_shift {p r x x' y y' b : ℝ}
    (hp : 0 ≤ p) (h : |(x'-y')-(x-y)| ≤ r)
    (h0 : x'-p*(x-y) ≤ b) :
    (1-p)*x'+p*y' ≤ b+p*r := by
  have h1 := (abs_le.mp h).1
  nlinarith only [mul_le_mul_of_nonneg_left h1 hp,h0]

theorem margin {h : ℝ} (hh : h ≤ 1/9000) :
    9/1000 < 30*(87392/100000-19/10*h)*(11442544/10000000) -
        29971/1000 -103*h-4/1000000 := by
  linarith

#print axioms coordinate
#print axioms forced
#print axioms beta_coefficient
#print axioms beta_product
#print axioms expected_positive
#print axioms mixture
#print axioms crossed
#print axioms paid_shift
#print axioms margin
end
end Prophet58.Three
