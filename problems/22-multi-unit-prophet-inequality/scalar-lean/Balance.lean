import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Prophet58

open Real Filter

noncomputable section

/-- Normalized directional derivative for transferring length from the second step
to the first. Here z is the powered input and y is the first step's output. -/
def balanceSlope (a s y z : ℝ) : ℝ :=
  a * (y ^ (-s / (1 - s)) - 1) +
    y * (1 - log y / (1 - s)) - z * (1 - log z)

theorem balanceSlope_lower {a h s z : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hhs : h ≤ s) (hs : s < 1)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 0 < (1 - h) * z - h * a) :
    a * ((h - s) * log ((1 - h) * z - h * a) + h * s) ≤
      (1 - s) * balanceSlope a s ((1 - h) * z - h * a) z := by
  let r := 1 - h
  let u := 1 - s
  let w := r * z
  let y := w - h * a
  have hr : 0 < r := by dsimp [r]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hw : 0 < w := mul_pos hr hz
  change 0 < y at hy
  have hru : u ≤ r := by dsimp [u, r]; linarith
  have hlogz := log_nonpos hz.le hz1
  have hlogr := log_le_sub_one_of_pos hr
  have hlogr' : log r ≤ -h := by dsimp [r] at hlogr; linarith
  have hbase : 0 ≤ u * (w * (1 - log w / u) - z * (1 - log z)) := by
    have h1 : 0 ≤ (u - r) * log z := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hru) hlogz
    have h2 : 0 ≤ (r - u) * h := mul_nonneg (sub_nonneg.mpr hru) hh
    have h3 := mul_le_mul_of_nonneg_left hlogr' hr.le
    have heq :
        u * (w * (1 - log w / u) - z * (1 - log z)) =
          z * (-u * h + (u - r) * log z - r * log r) := by
      dsimp [w]
      rw [log_mul hr.ne' hz.ne']
      field_simp [hu.ne']
      dsimp [r]
      ring
    rw [heq]
    exact mul_nonneg hz.le (by nlinarith only [h1, h2, h3])
  have hrelative : h * a ≤ w * (log w - log y) := by
    have hbound := log_le_sub_one_of_pos (div_pos hy hw)
    rw [log_div hy.ne' hw.ne'] at hbound
    have hbound' := mul_le_mul_of_nonneg_left hbound hw.le
    have heq : w * (y / w - 1) = y - w := by field_simp [hw.ne']
    rw [heq] at hbound'
    dsimp [y] at hbound' ⊢
    nlinarith only [hbound']
  have hchange :
      h * a * (s + log y) ≤
        u * (y * (1 - log y / u) - w * (1 - log w / u)) := by
    have heq :
        u * (y * (1 - log y / u) - w * (1 - log w / u)) =
          h * a * (log y - u) + w * (log w - log y) := by
      field_simp [hu.ne']
      dsimp [y]
      ring
    rw [heq]
    dsimp [u]
    nlinarith only [hrelative]
  have hexp : -s * log y ≤ u * (y ^ (-s / u) - 1) := by
    have hbound := add_one_le_exp (log y * (-s / u))
    rw [← rpow_def_of_pos hy] at hbound
    have hbound' := mul_le_mul_of_nonneg_left hbound hu.le
    have heq : u * (log y * (-s / u) + 1) = -s * log y + u := by
      field_simp [hu.ne']
      ring
    rw [heq] at hbound'
    nlinarith only [hbound']
  have hscaled := mul_le_mul_of_nonneg_left hexp ha
  change a * ((h - s) * log y + h * s) ≤ u * balanceSlope a s y z
  unfold balanceSlope
  change _ ≤ u * (a * (y ^ (-s / u) - 1) + _ - _)
  nlinarith only [hbase, hchange, hscaled]

theorem balanceSlope_pos {a h s z : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hhs : h ≤ s) (hs : s < 1)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 0 < (1 - h) * z - h * a) :
    0 < balanceSlope a s ((1 - h) * z - h * a) z := by
  have hy1 : (1 - h) * z - h * a ≤ 1 := by
    have h1 := mul_nonneg hh.le hz.le
    have h2 := mul_nonneg hh.le ha.le
    nlinarith only [hz1, h1, h2]
  have hlog := log_nonpos hy.le hy1
  have h1 : 0 ≤ (h - s) * log ((1 - h) * z - h * a) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hhs) hlog
  have h2 := mul_pos hh (hh.trans_le hhs)
  have h3 := mul_pos ha (add_pos_of_nonneg_of_pos h1 h2)
  have hb := balanceSlope_lower ha.le hh.le hhs hs hz hz1 hy
  exact pos_of_mul_pos_right (h3.trans_le hb) (by linarith)

#print axioms balanceSlope_pos


/-- One scalar update with mesh length h. -/
def step (a h x : ℝ) : ℝ :=
  (1 - h) * x ^ (1 / (1 - h)) - h * a

private theorem hasDerivAt_step {a t hd xd : ℝ} {h x : ℝ → ℝ}
    (hh : HasDerivAt h hd t) (hx : HasDerivAt x xd t)
    (hh1 : h t < 1) (hx0 : 0 < x t) :
    HasDerivAt (fun v => step a (h v) (x v))
      (x t ^ (1 / (1 - h t)) * xd / x t +
        hd * (x t ^ (1 / (1 - h t)) *
          (log (x t ^ (1 / (1 - h t))) - 1) - a)) t := by
  have hr : 1 - h t ≠ 0 := by linarith
  have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const _ _
  have hm := hc.sub hh
  have hl := hx.log hx0.ne'
  have hdv := hl.div hm hr
  have he := hdv.exp
  have hz : (fun v => x v ^ (1 / (1 - h v))) =ᶠ[nhds t]
      (fun v => exp (log (x v) / (1 - h v))) := by
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds hx0)] with v hv
    rw [rpow_def_of_pos hv]
    congr 1
    ring
  have hp := he.congr_of_eventuallyEq hz
  have hf := (hm.mul hp).sub (hh.mul_const a)
  convert hf using 1
  rw [log_rpow hx0, rpow_def_of_pos hx0]
  simp only [Pi.sub_apply, one_div, zero_sub]
  rw [div_eq_mul_inv (log (x t))]
  field_simp [hr, hx0.ne']
  ring

/-- The derivative of the two-step endpoint along a transfer at t = 0. -/
theorem hasDerivAt_transfer {a h s x : ℝ}
    (hh : h < 1) (hs : s < 1) (hx : 0 < x) (hy : 0 < step a h x) :
    HasDerivAt (fun t => step a (s - t) (step a (h + t) x))
      (step a h x ^ (s / (1 - s)) *
        balanceSlope a s (step a h x) (x ^ (1 / (1 - h)))) 0 := by
  have hfirst : HasDerivAt (fun t : ℝ => h + t) 1 0 := by
    simpa using (hasDerivAt_const 0 h).add (hasDerivAt_id' (x := (0 : ℝ)))
  have hsecond : HasDerivAt (fun t : ℝ => s - t) (-1) 0 := by
    simpa using (hasDerivAt_const 0 s).sub (hasDerivAt_id' (x := (0 : ℝ)))
  have hinner := hasDerivAt_step (a := a) hfirst (hasDerivAt_const 0 x)
    (by simpa using hh) hx
  simp only [add_zero, mul_zero, zero_div, zero_add, one_mul] at hinner
  have houter := hasDerivAt_step (a := a) hsecond hinner
    (by simpa using hs) (by simpa using hy)
  simp only [sub_zero, add_zero] at houter
  convert houter using 1
  let y := step a h x
  let z := x ^ (1 / (1 - h))
  let u := 1 - s
  have hu : u ≠ 0 := by dsimp [u]; linarith
  have he : s / u = 1 / u - 1 := by
    field_simp [hu]
    simp [u]
  have hpow := rpow_pos_of_pos hy (1 / u)
  change y ^ (s / u) * balanceSlope a s y z = _
  unfold balanceSlope
  change y ^ (s / u) * (a * (y ^ (-s / u) - 1) + y * (1 - log y / u) -
    z * (1 - log z)) = y ^ (1 / u) * (z * (log z - 1) - a) / y +
    (-1) * (y ^ (1 / u) * (log (y ^ (1 / u)) - 1) - a)
  have hy' : 0 < y := hy
  rw [show -s / u = -(s / u) by ring, rpow_neg hy'.le, he, rpow_sub_one hy'.ne',
    log_rpow hy']
  field_simp [hu, hy.ne', hpow.ne']
  ring

/-- The derivative of the two-step endpoint is positive in the interior of a
transfer with ordered lengths and a positive intermediate value. -/
theorem transfer_deriv_pos {a h s x : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hhs : h ≤ s) (hs : s < 1)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < step a h x) :
    0 < deriv (fun t => step a (s - t) (step a (h + t) x)) 0 := by
  have hh1 := hhs.trans_lt hs
  rw [(hasDerivAt_transfer hh1 hs hx hy).deriv]
  apply mul_pos (rpow_pos_of_pos hy _)
  exact balanceSlope_pos ha hh hhs hs (rpow_pos_of_pos hx _)
    (rpow_le_one hx.le hx1 (div_pos zero_lt_one (sub_pos.mpr hh1)).le) hy

#print axioms hasDerivAt_transfer
#print axioms transfer_deriv_pos

end

end Prophet58
