import Prophet58.SkewSafety
import Prophet58.HeatOrder

/-! A linear majorant of the inverse cube on a variance step. -/
namespace Prophet58.Skew
noncomputable section
open Set Real

theorem taper {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ (1+3/5*t)^2*(1-16/65*t)^3 := by
  have m (n : ℕ) : t^(n+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht.1 (pow_le_one₀ ht.1 ht.2)
  have e := ht.1
  have j : t^2 ≤ t := m 1
  have q : t^3 ≤ t := m 2
  have k : t^5 ≤ t := m 4
  linarith only [j,q,k,e,show 0 ≤ t^4 by positivity]

variable {v l t : ℝ}

theorem inward (hl : 0 ≤ l) (hu : l ≤ (1/25)^2)
    (h : floorV ≤ v-l) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < v-t*l ∧ (√v)^3 ≤ (1+3/5*t)*(√(v-t*l))^3 := by
  obtain ⟨p,q⟩ := segment hu h
  have a : 0 < v := by linarith only [p,hl]
  have d : 0 < v-t*l := by
    linarith only [p,mul_le_of_le_one_left hl ht.2]
  have n := ht.1
  have b : 0 ≤ 1-16/65*t := by linarith only [ht.2]
  have z : (1-16/65*t)*v ≤ v-t*l := by
    linarith only [mul_le_mul_of_nonneg_left q n]
  refine ⟨d,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,← pow_mul,← pow_mul,show 3*2=2*3 by decide,
    pow_mul (√v),pow_mul (√(v-t*l)),sq_sqrt a.le,sq_sqrt d.le]
  have j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg b a.le) z 3) (sq_nonneg (1+3/5*t))
  linarith only [j,mul_le_mul_of_nonneg_right (taper ht)
    (show 0 ≤ v^3 by positivity)]

theorem upper_line {f g j : ℝ → ℝ} {B : ℝ} (a : Heat.deriv f g) (b : Heat.deriv g j)
    (u : ∀ t ∈ Icc (0:ℝ) 1, j t ≤ (1+3/5*t)*B) :
    f 1 ≤ f 0 + g 0 + 3/5*B := by
  let F := fun x => f x-x^3*B/10
  let G := fun x => g x-3*x^2*B/10
  let J := fun x => j x-3/5*x*B
  have p : Heat.deriv F G := by
    intro t ht
    convert (a t ht).sub (((hasDerivAt_pow 3 t).mul_const B).div_const 10) using 1
  have q : Heat.deriv G J := by
    intro t ht
    convert (b t ht).sub ((((hasDerivAt_pow 2 t).const_mul 3).mul_const B).div_const 10)
      using 1
    norm_num [J]
    ring
  have r : ∀ t ∈ Icc (0:ℝ) 1, J t ≤ B := by
    intro t ht
    unfold J
    linarith only [u t ht]
  have e := Heat.upper2 p q r
  norm_num [F,G] at e
  linarith only [e]

end
end Prophet58.Skew
