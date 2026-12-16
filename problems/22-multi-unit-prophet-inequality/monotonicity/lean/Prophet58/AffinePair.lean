import Prophet58.BandBound

/-! A strengthened consequence of the two-choice error estimates.
The earlier estimates allow a common normalized constant over the
first twelve increments. -/
namespace Prophet58.Affine
noncomputable section
open Threshold Band

private theorem scale_pair {x y z u v : ℝ} (hx : 5 ≤ x)
    (ha : 1 < y) (hb : 1 < z)
    (h : x^2*(y-u) ≤ 1/100) (g : (x+1)^2*(z-v) ≤ 1/100)
    (p : u ≤ 3/2) (q : v ≤ 3/2)
    (l : (x+1)^2*(v-z) ≤ 33/100) (st : 38/100 ≤ (x+1)^2*(v-u)) :
    1/(135*(x+1)^2) ≤ y⁻¹-z⁻¹ := by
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

theorem pairwise_gap {m : ℕ} (ha : 2 ≤ m) (hu : m < 252)
    (h : certified m) (h' : certified (m+1)) :
    1/(135*((m:ℝ)+4)^2) ≤ val 2 (m+3) - val 2 (m+4) := by
  obtain ⟨A⟩ := maximizer 1 m
  obtain ⟨B⟩ := maximizer 1 (m+1)
  obtain ⟨l,h1,_⟩ := estimates A h
  obtain ⟨r,h2,h3⟩ := estimates B h'
  rw [Nat.cast_succ,show (m:ℝ)+1+3=m+4 by ring] at h2 h3
  have h4 := step_real ha hu
  rw [show (m:ℝ)+4=m+3+1 by ring] at h2 h3 h4 ⊢
  have hm : (2:ℝ) ≤ m := by exact_mod_cast ha
  rw [show m+3=1+m+2 by omega,show m+4=1+(m+1)+2 by omega,A.sharp,B.sharp]
  exact scale_pair (by linarith only [hm]) A.gap B.gap h1 h2 l r h3 h4

end
end Prophet58.Affine
