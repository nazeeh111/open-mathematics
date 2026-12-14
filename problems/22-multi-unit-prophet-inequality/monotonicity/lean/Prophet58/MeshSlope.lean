import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A second-order strengthening of the scalar estimate in
scalar-lean/Balance.lean. The chain rule uses its original calculation. -/

namespace Prophet58.Mesh

open Real Filter

noncomputable section

/-- Normalized directional derivative for transferring length from the second step
to the first. Here z is the powered input and y is the first step's output. -/
def balanceSlope (a s y z : ℝ) : ℝ :=
  a * (y ^ (-s / (1 - s)) - 1) +
    y * (1 - log y / (1 - s)) - z * (1 - log z)

theorem discount_log {t : ℝ} (hp : 0 ≤ t) (hu : t < 1) :
    log (1-t) ≤ -t - t^2/2 := by
  let f := fun x : ℝ => -x-x^2/2-log (1-x)
  have d (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt f (x^2/(1-x)) x := by
    have h := sub_pos.mpr (hx.2.trans_lt hu)
    have u := hasDerivAt_id' x
    unfold f
    convert (u.neg.sub ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((u.const_sub (1:ℝ)).log h.ne') using 1
    norm_num
    field_simp
    ring
  have v : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have u : x ∈ Set.Icc 0 t := interior_subset hx
      rw [(d x u).deriv]
      exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (u.2.trans hu.le))
  have e := v (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simpa [f,sub_nonneg] using e

theorem remainder {w y : ℝ} (hy : 0 < y) (hw : y ≤ w) :
    w-y+(w-y)^2/(2*w) ≤ w*(log w-log y) := by
  have h := hy.trans_le hw
  have u := discount_log (sub_nonneg.mpr ((div_le_one h).mpr hw))
    (show 1-y/w < 1 by linarith only [div_pos hy h])
  rw [sub_sub_cancel,log_div hy.ne' h.ne'] at u
  have v := mul_le_mul_of_nonneg_left u h.le
  have e : w * (-(1-y/w)-(1-y/w)^2/2) = -(w-y+(w-y)^2/(2*w)) := by
    field_simp
    ring
  linarith only [v,e]

theorem balanceSlope_lower {a h s z : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hhs : h ≤ s) (hs : s < 1)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 0 < (1 - h) * z - h * a) :
    a * ((h - s) * log ((1 - h) * z - h * a) + h * s + h^2) ≤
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
  have hlogr' : log r ≤ -h-h^2/2 := discount_log hh (hhs.trans_lt hs)
  have hbase : w*h^2/2 ≤ u * (w * (1 - log w / u) - z * (1 - log z)) := by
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
    have hh' := mul_le_mul_of_nonneg_left
      (show r*h^2/2 ≤ -u*h+(u-r)*log z-r*log r by linear_combination h1 + h2 + h3) hz.le
    dsimp [w]
    linarith only [hh']
  have hrelative : h * a+(h*a)^2/(2*w) ≤ w * (log w - log y) := by
    have v := remainder hy (show y ≤ w from sub_le_self w (mul_nonneg hh ha))
    rwa [show w-y=h*a by unfold y;ring] at v
  have extra : a*h^2 ≤ w*h^2/2+(h*a)^2/(2*w) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : (0:ℝ) < 2*w)]
    linear_combination mul_nonneg (sq_nonneg h) (sq_nonneg (w-a))
  have hchange :
      h * a * (s + log y) + (h*a)^2/(2*w) ≤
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
  change a * ((h - s) * log y + h * s + h^2) ≤ u * balanceSlope a s y z
  unfold balanceSlope
  change _ ≤ u * (a * (y ^ (-s / u) - 1) + _ - _)
  nlinarith only [hbase, hchange, hscaled, extra]

/-- One scalar update with mesh length h. -/
def step (a h x : ℝ) : ℝ :=
  (1 - h) * x ^ (1 / (1 - h)) - h * a

theorem hasDerivAt_step {a t hd xd : ℝ} {h x : ℝ → ℝ}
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

end
end Prophet58.Mesh
