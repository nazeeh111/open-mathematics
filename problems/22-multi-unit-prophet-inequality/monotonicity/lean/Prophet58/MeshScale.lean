import Prophet58.MeshGain

/-! Convert the derivative estimate to a rational drop. -/
namespace Prophet58.Mesh
noncomputable section
open Real

theorem ratio_power {n : ℝ} (hn : 10 ≤ n) :
    3*(n+1)^3 ≤ 5*n*(n-1)^2 := by
  have p : 0 ≤ n-10 := sub_nonneg.mpr hn
  linarith only [pow_nonneg p 3,sq_nonneg (n-10),p]

theorem margin {n a : ℝ} (hn : 10 ≤ n) :
    12*a^2/(55*n^2) ≤ a^2*(n-1)^2/(exp 1*n*(n+1)^3) := by
  have p : 0 < n := by linarith only [hn]
  have e := mul_le_mul_of_nonneg_right
    (show 12 * exp 1 ≤ 33 by linarith only [exp_one_lt_d9])
    (show 0 ≤ (n+1)^3 by positivity)
  have g : 12*exp 1*(n+1)^3 ≤ 55*n*(n-1)^2 := by
    linarith only [e,ratio_power hn]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ a^2*n)]

theorem convert_ratio {n a b : ℝ} (hn : 10 ≤ n) (ha : 2/7 ≤ a) (hu : a ≤ 1)
    (hg : 12*a^2/(55*n^2) ≤ b-a) :
    1/(100*n^2) < (1+a)⁻¹-(1+b)⁻¹ := by
  have p : 0 < n := by linarith only [hn]
  have a0 : 0 < a := by linarith only [ha]
  have z : 0 < b-a := lt_of_lt_of_le (by positivity) hg
  have b0 : 0 < b := by linarith only [a0,z]
  have e : (1+a)⁻¹-(1+b)⁻¹=(b-a)/((1+a)*(1+b)) := by field_simp
  have a₁ : (1+a)^2 ≤ (9*a/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2
  have a₂ := mul_le_mul_of_nonneg_right hu z.le
  have a₃ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n^2 by nlinarith only [hn]) z.le
  have g := (div_le_iff₀ (by positivity : 0 < 55*n^2)).mp hg
  rw [e,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [a₁,a₂,a₃,g,z]

end
end Prophet58.Mesh
