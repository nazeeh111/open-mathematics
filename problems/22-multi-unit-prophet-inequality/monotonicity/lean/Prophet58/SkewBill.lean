import Prophet58.SkewUnits
import Prophet58.SkewReserve
import Prophet58.SkewEnd
import Prophet58.SkewPool

/-! Local comparison of corrected potentials at a legal interior visit. -/
namespace Prophet58.Skew
noncomputable section
open Real Set Heat

def value (h c v A x : ℝ) :=
  potential (√v) (h*A/6) x + reserve h c v

variable {p c g h a s v A : ℝ}

theorem majorize (hh : 0 < h) (hw : h ≤ 1/25)
    (hc : 0 ≤ c) (hv : safe v A) (x : ℝ) :
    max 0 x ≤ value h c v A x :=
  le_add_of_le_of_nonneg (support (sqrt_pos.mpr hv.pos) (hv.size hh hw) x) (reserve_nn hc hv h)

theorem fee_step (hq : p ≤ 1) (hg : g ∈ Icc (0:ℝ) 1) (h : ℝ) (h₀ : a ≤ c)
    (e : c=a+12/5*s) :
    (1-p)*(h*g)^2*(21/5*max 0 (p-c)) ≤ fee a h s p := by
  unfold fee
  rw [← e]
  rcases le_total p c with t|t
  · rw [max_eq_left (sub_nonpos.mpr t),mul_zero,mul_zero,mul_zero]
  have q := mul_le_of_le_one_right (sq_nonneg h) (show g^2 ≤ 1 from pow_le_one₀ hg.1 hg.2)
  rw [mul_pow]
  have d := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hq)
  have l := mul_le_mul_of_nonneg_right (sub_le_sub_left (h₀.trans t) (1:ℝ)) (sq_nonneg h)
  have u := mul_le_mul_of_nonneg_right (d.trans l) (le_max_left 0 (p-c))
  linarith only [u]

theorem adjusted_size {l : ℝ} (hh : 0 < h) (hw : h ≤ 1/25)
    (q : safe (v-l) (A-signed c g*l)) :
    |h*A/6-h*signed c g/6*l| ≤ (√(v-l))^3/27 := by
  rw [show h*A/6-h*signed c g/6*l=h*(A-signed c g*l)/6 by ring]
  exact q.size hh hw

set_option maxHeartbeats 850000 in
theorem local_comparison (hp : 0 < p) (hq : p < 1) (hg : g ∈ Icc (0:ℝ) 1)
    (hh : 0 < h) (hw : h ≤ 1/25) (hc : 0 < c) (hu : c ≤ 1)
    (h₀ : a ≤ c) (e : c=a+12/5*s) (hv : safe v A)
    (hl : safe (v-ls p g c (h*g)) (A-signed c g*ls p g c (h*g)))
    (hr : safe (v-lr p g c (h*g)) (A-signed c g*lr p g c (h*g))) (x : ℝ) :
    mix p (value h c (v-ls p g c (h*g)) (A-signed c g*ls p g c (h*g)) (x+ds p (h*g)))
      (value h c (v-lr p g c (h*g)) (A-signed c g*lr p g c (h*g)) (x+dr p (h*g))) ≤
      value h c v A x+fee a h s p := by
  have small : c*(h*g)^2 ≤ (1/25)^2 := by
    have b := mul_le_of_le_one_right hh.le hg.2
    exact (mul_le_of_le_one_left (sq_nonneg _) hu).trans
      (pow_le_pow_left₀ (mul_nonneg hh.le hg.1) (b.trans hw) 2)
  have step := both_steps hp hq hg hc.le small hl.low hr.low (adjusted_size hh hw hl)
    (adjusted_size hh hw hr) x
  have price := standardized hv hp hq.le hc hu hg hh hw x
  have d := mul_le_mul_of_nonneg_left price
    (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (h*g)))
  have q := reserve_mix hc.le hp.le hq.le hv.pos hl.pos hr.pos h
  have r := fee_step hq.le hg h h₀ e
  have shift (l : ℝ) : h*(A-signed c g*l)/6=h*A/6-h*signed c g/6*l := by ring
  simp only [value,shift,mix,density] at step q ⊢
  linarith only [step,d,q,r]

end
end Prophet58.Skew
