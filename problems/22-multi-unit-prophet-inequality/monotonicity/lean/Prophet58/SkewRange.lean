import Prophet58.SkewHermite
import Prophet58.SkewFlow

/-! Uniform fourth-derivative control for every admissible signed
correction, including negative arguments. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Heat

theorem reflect (t : ℝ) : height (-t) = height t := by rw [height,height,neg_sq]
theorem abs_height (t : ℝ) : height |t| = height t := by rw [height,height,sq_abs]
theorem abs_h3 (t : ℝ) : |h3 (|t|)| = |h3 t| := by
  rcases le_total 0 t with d|d
  · rw [abs_of_nonneg d]
  rw [abs_of_nonpos d,show h3 (-t)= -h3 t by unfold h3;ring,abs_neg]

theorem third_bound (t : ℝ) : |h3 t| * height t ≤ 56/100 := by
  have a := third_p (abs_nonneg t)
  have b := third_m (abs_nonneg t)
  rw [abs_height] at a b
  rw [← abs_h3]
  rcases le_total 0 (h3 |t|) with h|h
  · rw [abs_of_nonneg h]
    linarith only [a]
  rw [abs_of_nonpos h]
  linarith only [b]

private theorem half {b t : ℝ} (hb : |b| ≤ 1/27) (ht : 0 ≤ t) :
    -(43/100) ≤ (h2 t + b*h5 t)*height t ∧
    (h2 t + b*h5 t)*height t ≤ 22/100 := by
  have f := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (abs_nonneg (h5 t*height t))
  have q := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (abs_nonneg (h5 t*height t))
  rcases le_total 0 (h5 t*height t) with h|h
  · rw [abs_of_nonneg h] at f q
    constructor
    · linarith only [f,lower_p ht]
    · linarith only [q,upper_p ht]
  rw [abs_of_nonpos h] at f q
  constructor
  · linarith only [q,lower_m ht]
  · linarith only [f,upper_m ht]

theorem both {b : ℝ} (hb : |b| ≤ 1/27) (t : ℝ) :
    -(43/100) ≤ (h2 t + b*h5 t)*height t ∧
    (h2 t + b*h5 t)*height t ≤ 22/100 := by
  rcases le_total 0 t with h|h
  · exact half hb h
  have d := half (show |-b| ≤ 1/27 from (abs_neg b).le.trans hb) (neg_nonneg.mpr h)
  rwa [reflect,show h2 (-t)=h2 t by rw [h2,h2,neg_sq],
    show h5 (-t)= -h5 t by unfold h5;ring,neg_mul_neg] at d

theorem fourth_bound {b r : ℝ} (hr : 0 < r) (hb : |b| ≤ r^3/27) (x : ℝ) :
    -(43/100/r^3) ≤ fourthD r b x ∧ fourthD r b x ≤ 22/100/r^3 := by
  have u : |b/r^3| ≤ 1/27 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < r^3),div_le_iff₀ (by positivity)]
    linarith only [hb]
  have a := both u (x/r)
  have e : fourthD r b x = ((h2 (x/r)+b/r^3*h5 (x/r))*height (x/r))/r^3 := by
    unfold fourthD bend d5 h2
    field_simp
    ring
  rw [e,← neg_div]
  exact ⟨div_le_div_of_nonneg_right a.1 (by positivity),
    div_le_div_of_nonneg_right a.2 (by positivity)⟩

end
end Prophet58.Skew
