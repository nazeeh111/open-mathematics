import Prophet58.BoundaryGeomLaw
import Prophet58.BoundaryGeomStep

/-! Translation of the put comparison into a bound for a positive
part after shifting and multiplying by an arbitrary nonnegative weight. -/
namespace Prophet58.Geom
noncomputable section

def call (x t : ℝ) := max 0 (x+t)
def average (q w : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑' i, mass q i*f (t+w*jump q i)

variable {q u w : ℝ} (hq : 0 ≤ q) (hu : q < 1)
set_option maxHeartbeats 600000

private theorem split (h : 0 < w) (x u : ℝ) :
    max 0 (x+w*u) = x+w*u+w*max 0 (-x/w-u) := by
  have e : w*(-x/w-u)=-(x+w*u) := by field_simp;ring
  rw [mul_max_of_nonneg _ _ h.le,mul_zero,e]
  rcases le_total 0 (x+w*u) with a|a
  · rw [max_eq_right a,max_eq_left (neg_nonpos.mpr a),add_zero]
  rw [max_eq_left a,max_eq_right (neg_nonneg.mpr a),add_neg_cancel]

include hq hu

theorem idle (f : ℝ → ℝ) (t : ℝ) : average q 0 f t = f t := by
  have e := (mass_one hq hu).mul_right (f t)
  rw [one_mul] at e
  simpa only [average,zero_mul,add_zero] using e.tsum_eq

theorem priced (h : 0 < w) (x t : ℝ) :
    average q w (call x) t = x+t+w*put q (-(x+t)/w) := by
  have a := (mass_one hq hu).mul_right (x+t)
  have b := (mean_zero hq hu).mul_left w
  have c := (geometric_put hq hu (-(x+t)/w)).mul_left w
  have k := ((a.add b).add c).tsum_eq
  rw [one_mul,mul_zero,add_zero] at k
  refine Eq.trans ?_ k
  unfold average
  apply tsum_congr
  intro i
  dsimp only [call]
  rw [← add_assoc,split h]
  ring

theorem first (hw : 0 ≤ w) (ha : 0 ≤ u) (hb : u ≤ q) (x t : ℝ) :
    u*average q w (call (x-(1-u)*w)) t + (1-u)*call (x+u*w) t ≤
    average q w (call x) t := by
  rcases hw.eq_or_lt with eq|h
  · subst w
    rw [idle hq hu,idle hq hu,mul_zero,mul_zero,sub_zero,add_zero]
    exact le_of_eq (by ring)
  rw [priced hq hu h,priced hq hu h]
  have a : -(x-(1-u)*w+t)/w = -(x+t)/w+(1-u) := by field_simp;ring
  have b : call (x+u*w) t = x+t+w*u+w*max 0 (-(x+t)/w-u) := by
    unfold call
    rw [show x+u*w+t=x+t+w*u by ring,split h]
  rw [a,b]
  linarith only [mul_le_mul_of_nonneg_left (one_step hq hu ha hb (-(x+t)/w)) h.le]

end
end Prophet58.Geom
