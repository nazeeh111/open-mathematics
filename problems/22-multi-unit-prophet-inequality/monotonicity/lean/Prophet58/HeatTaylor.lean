import Prophet58.HeatSpace
import Prophet58.HeatTime
import Prophet58.HeatMeans

/-! A one-step upper estimate that includes the mixed cubic
term between the change of position and the change of variance. -/
namespace Prophet58.Heat
noncomputable section
open Real Bulk.Normal
variable {v w l : ℝ}

theorem one_step (hv : 1/324 ≤ v) (hl : 0 ≤ l) (hu : l ≤ 1/2500)
    (hw : 0 < w) (hd : w ≤ v-l) (x d : ℝ) :
    call (√w) (x+d) ≤ call (√v) x+
      main (point (x/√v)) (phi (√v) x) (slope (√v) x) d l+
      2/5/(√v)^3*error d l := by
  have h : 0 < v := by linarith only [hv]
  have r := sqrt_pos.mpr h
  have a := (call_inc hw hd (x+d)).trans (temporal hv hl hu (x+d))
  have b := spatial r x d
  have c := mul_le_mul_of_nonneg_left (density_step r x d) hl
  unfold main error
  linarith only [a,b,c]

variable {p g a h s t : ℝ}

def report (p g a h r A B : ℝ) :=
  (p-a)*A/2+p*(h*g)*(2*p-1-3*a*(1-g))*B/6+
    (2/5/r^3)*(h*g)^2*(p*(1/24+a/4)+5*a^2/32)

theorem two_steps (hv : 1/324 ≤ v) (hp : 0 < p) (hq : p < 1)
    (hg : 0 ≤ g) (hi : g ≤ 1) (ha : 0 ≤ a) (hu : a*(h*g)^2 ≤ 1/2500)
    (hs : 0 < s) (es : s ≤ v-ls p g a (h*g)) (ht : 0 < t) (et : t ≤ v-lr p g a (h*g))
    (x : ℝ) :
    mix p (call (√s) (x+ds p (h*g))) (call (√t) (x+dr p (h*g))) ≤
    call (√v) x+(1-p)*(h*g)^2*report p g a h (√v) (phi (√v) x) (slope (√v) x) := by
  let u := h*g
  let P := point (x/√v)
  let A := phi (√v) x
  let B := slope (√v) x
  have r : 0 < v := by linarith only [hv]
  obtain ⟨f,j⟩ := levels hp.le hq.le hg hi ha u
  have c := mix_mono hp.le hq.le
    (one_step hv f.1 (f.2.trans hu) hs es x (ds p u))
    (one_step hv j.1 (j.2.trans hu) ht et x (dr p u))
  have e := cubic p g a u P A B
  have w := mul_le_mul_of_nonneg_left (fourth hp.le hq.le hg hi ha u)
    (show 0 ≤ 2/5/(√v)^3 by positivity)
  refine c.trans ?_
  unfold mix at e w ⊢
  unfold P A B at e
  simp only [u] at e w ⊢
  unfold report
  linarith only [e,w]

end
end Prophet58.Heat
