import Prophet58.BulkProfile
import Mathlib.Tactic.FieldSimp

/-! A local balance for a forced-event probability. The squared
innovation controls the change of scale. A logarithmic term pays
for replacing the extremal value of the score on a segment by the
smaller endpoint value. -/
namespace Prophet58.Bulk
noncomputable section

def charge (a h p : ℝ) := 10*h^2 * max 0 (p-a)

def deduction (h R L : ℝ) := L/(2*R)+(8/5)*h/R^2

variable {p g a b h r d L D x y : ℝ}

theorem charge_nonneg (a h p : ℝ) : 0 ≤ charge a h p :=
  mul_nonneg (by positivity) (le_max_left _ _)

theorem deduction_nonneg (hh : 0 ≤ h) (hr : 0 < r) (hL : 0 ≤ L) :
    0 ≤ deduction h r L := by unfold deduction;positivity

theorem wide (hp : 0 ≤ p) (hb : p ≤ 1) (hr : 0 < r) (hd : 0 ≤ d)
    (hv : b ≤ 2/5) (hn : 0 ≤ D) (he : p*(1-p)*d^2 ≤ 2*b*D)
    (hw : (4/5)*h*g ≤ r*d) :
    p*(1-p)*h*g*d ≤ r*D := by
  have t := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hb)) hd)
  have u := mul_le_mul_of_nonneg_left he hr.le
  have v := mul_le_mul_of_nonneg_right hv (mul_nonneg hr.le hn)
  linarith only [t,u,v]

theorem square_balance (hp : 0 ≤ p) (hb : p ≤ 1) (hv : 0 < b)
    (he : p*(1-p)*d^2 ≤ 2*b*D) :
    2*r*(p*(1-p)*h*g*d) ≤ 2*r^2*D+p*(1-p)*h^2*g^2*b := by
  have t := mul_le_mul_of_nonneg_left (sq_nonneg (r*d-b*h*g))
    (mul_nonneg hp (sub_nonneg.mpr hb))
  have u := mul_le_mul_of_nonneg_left he (sq_nonneg r)
  apply le_of_mul_le_mul_left _ hv
  linarith only [u,t]

theorem rate_excess (hp : 0 ≤ p) (hb : p ≤ 1) (hg : g ≤ 1) (hz : 0 ≤ g)
    (hv : 0 ≤ b) (hu : b ≤ 2/5) (hr : 1/50 ≤ r) (a h : ℝ) :
    p*(1-p)*h^2*g^2*b ≤ (1-p)*g^2*(a*h^2)*b + 2*r*charge a h p := by
  have q : (1-p)*g^2*b ≤ 2/5 := by
    refine le_trans ?_ hu
    exact mul_le_of_le_one_left hv (mul_le_one₀ (by linarith) (sq_nonneg _)
      (pow_le_one₀ hz hg))
  have z := sub_nonneg.mpr hb
  have v := mul_le_mul (le_max_right (0:ℝ) (p-a)) q
    (by positivity) (le_max_left _ _)
  have w := mul_le_mul_of_nonneg_left v (sq_nonneg h)
  have u := mul_le_mul_of_nonneg_right hr (charge_nonneg a h p)
  unfold charge at *
  linarith only [w,u]

theorem narrow (hp : 0 ≤ p) (hb : p ≤ 1) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hz : 0 ≤ g) (hg : g ≤ 1) (hr : 1/50 ≤ r)
    (hv : 0 < b) (hu : b ≤ 2/5) (hl : b-4*d ≤ L)
    (he : p*(1-p)*d^2 ≤ 2*b*D) (hs : r*d ≤ (4/5)*h*g) :
    p*(1-p)*h*g*d ≤ r*D+(1-p)*g^2*(a*h^2)*deduction h r L+charge a h p := by
  have t := square_balance (g := g) (h := h) (r := r) hp hb hv he
  have u := rate_excess hp hb hg hz hv.le hu hr a h
  have r0 : 0 < r := by linarith only [hr]
  have w : b ≤ 2*r*deduction h r L := by
    have q := mul_le_of_le_one_right hh hg
    have a := mul_le_mul_of_nonneg_left hl r0.le
    have e : 2*r*deduction h r L = L+16*h/(5*r) := by
      unfold deduction
      field_simp
      ring
    rw [e,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [a,hs,q]
  have p0 := sub_nonneg.mpr hb
  have v := mul_le_mul_of_nonneg_left w
    (show 0 ≤ (1-p)*g^2*(a*h^2) by positivity)
  apply le_of_mul_le_mul_left _ r0
  linarith only [t,u,v]

theorem balance {I : ℝ → ℝ} (hc : Profile I) (hp : 0 ≤ p) (hb : p ≤ 1)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hz : 0 ≤ g) (hg : g ≤ 1) (hr : 1/50 ≤ r)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hl : 0 ≤ L)
    (eq : L=min (I x) (I y)) :
    p*(1-p)*h*g*(y-x) ≤ r*(I (mix p x y)-mix p (I x) (I y))+
      (1-p)*g^2*(a*h^2)*deduction h r L + charge a h p := by
  have r0 : 0 < r := by linarith
  have p0 := sub_nonneg.mpr hb
  have v := hc.concave hp hb hx hx' hy hy'
  have t := deduction_nonneg hh r0 hl
  have z := charge_nonneg a h p
  rcases le_total y x with u|u
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr u)).trans
      (by positivity)
  obtain ⟨B,hB,hC,lb,lc,gap⟩ := hc.curve hp hb hx hy' u
  rcases le_total (4/5*h*g) (r*(y-x)) with w|w
  · exact (wide hp hb r0 (sub_nonneg.mpr u) hC v gap w).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right z))
  exact narrow hp hb ha hh hz hg hr hB hC (le_trans (le_min lb lc) eq.ge) gap w

end
end Prophet58.Bulk
