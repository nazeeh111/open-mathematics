import Prophet58.BandFlow
import Prophet58.BandIndex

/-! Uniform arithmetic error budgets for horizons five to 255. -/

namespace Prophet58.Band
noncomputable section

theorem budget {m : ℕ} (hu : m ≤ 252) :
    ((m:ℝ)+3)^2 * allowance (m+1) ≤ 1/100 ∧
    ((m:ℝ)+3)^2 * (allowance (m+1)+
      (2*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+3)) ≤ 4/100 := by
  have h : (m:ℝ) ≤ 252 := by exact_mod_cast hu
  have ht : ((m:ℝ)+3)^2 ≤ 255^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw : 2*((m:ℝ)+1)+1 ≤ 510 := by linarith
  have e := mul_le_mul ht hw (by positivity) (by positivity)
  have u := mul_le_mul e (show (m:ℝ)+3 ≤ 255 by linarith)
    (by positivity) (by positivity)
  rw [allowance,Nat.cast_succ,toll,epsilon]
  constructor <;> linarith only [e,u]

theorem cut_budget {m : ℕ} {ts : List Tile} (h : 100*(m+3)^2*total ts ≤ 23*base) :
    ((m:ℝ)+3)^2 * (5/4*real (total ts)) ≤ 29/100 := by
  have t := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at t
  rw [real,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ base_pos (by norm_num)]
  linarith only [t,base_pos]

theorem step_real {m : ℕ} (ha : 2 ≤ m) (hu : m < 252) :
    38/100 ≤ ((m:ℝ)+4)^2 * (real (nominal (m+1))-real (nominal m)) := by
  have h := gap ha hu
  simp only [step,decide_eq_true_eq] at h
  have t := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at t
  rw [real,real,← sub_div,← mul_div_assoc,div_le_div_iff₀ (by norm_num) base_pos]
  linarith only [t]

theorem scale_step {x y z u v : ℝ} (hx : 5 ≤ x)
    (ha : 1 < y) (hb : 1 < z)
    (h : x^2*(y-u) ≤ 1/100) (g : (x+1)^2*(z-v) ≤ 1/100)
    (p : u ≤ 3/2) (q : v ≤ 3/2)
    (l : (x+1)^2*(v-z) ≤ 33/100) (st : 38/100 ≤ (x+1)^2*(v-u)) :
    1/(200*(x+1)^2) ≤ y⁻¹-z⁻¹ := by
  have t : 1 ≤ x^2 := by nlinarith only [hx]
  have w : 1 ≤ (x+1)^2 := by nlinarith only [hx]
  have a : y ≤ 2 := by
    by_contra! b
    linarith only [mul_le_mul t (show 1/2 ≤ y-u by linarith only [b,p])
      (by norm_num) (sq_nonneg x),h]
  have b : z ≤ 2 := by
    by_contra! c
    linarith only [mul_le_mul w (show 1/2 ≤ z-v by linarith only [c,q])
      (by norm_num) (sq_nonneg _),g]
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have e : (x+1)^2*(y-u) ≤ 2/100 := by
    by_cases hh : y ≤ u
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hh))
        (by norm_num)
    have a : (x+1)^2 ≤ 2*x^2 := by nlinarith only [hx]
    exact le_trans (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (le_of_not_ge hh)))
      (by linarith only [h])
  have eq : y⁻¹-z⁻¹ = (z-y)/(y*z) := by field_simp
  have hp : 0 < x+1 := by linarith
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul a b hz.le (by norm_num),e,l,st]

theorem factor {x : ℝ} (hx : 5 ≤ x) :
    1/(1000*x)*Real.sqrt (2/((x+1)*(x+1-2))) ≤ 1/(200*(x+1)^2) := by
  have h : 0 < x := by linarith
  have t : 0 < x+1-2 := by linarith
  have v : Real.sqrt (2/((x+1)*(x+1-2))) ≤ 2/x := by
    rw [Real.sqrt_le_iff,div_pow]
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hx]
  refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hx]

end
end Prophet58.Band
