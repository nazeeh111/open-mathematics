import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebra of interval growth

These lemmas establish the scalar factors in the induction with idle
participants and the chord identity in the simultaneous comparisons.
They do not postulate or construct a decomposition of an event order.
-/
namespace IrvingLeather.Interval
noncomputable section
set_option maxHeartbeats 900000

theorem chord (r d l p : ℝ) :
    (r+d*p)^2 + d*(2*r+d*p)*(l-2*p) - (r+d*(l-p))^2 =
      d^2*(l-p)*(2*p-l) := by ring

theorem step (r d p : ℝ) :
    3*(r+d*p)^2-2*r^2 = r^2+d*(2*r+d*p)*(4*p-p) := by ring

private theorem small_product (f g p q r : ℝ) (hp : p ≤ f) (hq : q ≤ g)
    (hpr : p ≤ r) (hg : g ≤ r) :
    f*g-p*q ≤ r*(f-p+g-q) := by
  linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hp),
                 mul_le_mul_of_nonneg_right hpr (sub_nonneg.mpr hq)]

/-- Increment of an independent product when both old factors are small. -/
theorem independent (f g p q r a : ℝ) (hp : p ≤ f) (hq : q ≤ g)
    (hpr : p ≤ r) (hqr : q ≤ r) (hs : f+g ≤ 2*a) :
    2*(f*g-p*q) ≤ (r+max r a)*(f-p+g-q) := by
  have nonneg : 0 ≤ f-p+g-q := by linarith
  have h := mul_le_mul_of_nonneg_right (le_max_left r a) nonneg
  rcases le_total g r with hg | hg
  · linarith only [small_product _ _ _ _ _ hp hq hpr hg, h]
  rcases le_total f r with hf | hf
  · linarith only [small_product _ _ _ _ _ hq hp hqr hf, h]
  have lo : 0 ≤ f+g-2*r := by linarith
  have h₁ : f+g-2*r ≤ 2*(max r a-r) := by linarith [le_max_right r a]
  have h₂ : f+g-2*r ≤ f-p+g-q := by linarith
  have bound := mul_le_mul h₁ h₂ lo (lo.trans h₁)
  linarith only [bound, sq_nonneg (f-g),
                 mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hqr)]

def rate (r a : ℝ) : ℝ := 2*(1-r)*(r+max r a)
def goal (r : ℝ) : ℝ := 3-2*r^2

theorem localGrowth (f g p q r a d : ℝ) (hp : p ≤ f) (hq : q ≤ g)
    (hpr : p ≤ r) (hqr : q ≤ r) (hs : f+g ≤ 2*a) (hr : 0 ≤ r)
    (hd : f-p+g-q ≤ 4*(1-r)*d) :
    f*g-p*q ≤ rate r a*d := by
  have h : 0 ≤ r+max r a := add_nonneg hr (hr.trans (le_max_left _ _))
  unfold rate
  linarith only [independent f g p q r a hp hq hpr hqr hs,
                 mul_le_mul_of_nonneg_left hd h]

private theorem full (r a : ℝ) (hr : 0 ≤ r) (hh : r ≤ 1/2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a^2 + rate r a*(2-a) ≤ goal r := by
  unfold goal rate
  rcases le_total a r with ar | ra
  · rw [max_eq_left ar]
    have h : 0 ≤ 4*(1-r)*r*a :=
      mul_nonneg (mul_nonneg (by linarith) hr) ha
    have aa := mul_le_mul ar ar ha (ha.trans ar)
    have rr := mul_le_mul hh hh hr (by linarith)
    linarith only [aa, rr, sq_nonneg (2*r-1), h]
  · rw [max_eq_right ra]
    have k : 0 ≤ (1-a)*((1-2*r)*(1-a)+2*(1-r+r^2)) := by
      apply mul_nonneg (by linarith)
      exact add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith [sq_nonneg r])
    linarith only [k]

/-- Start at a largest window and add the other windows in either direction. -/
theorem anchor (r a b : ℝ) (hr : 0 ≤ r) (hh : r ≤ 1/2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hab : a ≤ b) (hb2 : b ≤ 2) :
    2*(a^2+rate r a*(b-a)) ≤ goal r*b := by
  have rr := mul_le_mul hh hh hr (by linarith)
  have low : 2*a^2 ≤ goal r * a := by
    unfold goal
    have h : 2*a ≤ 3-2*r^2 := by linarith only [rr, ha1]
    linarith only [mul_le_mul_of_nonneg_right h ha]
  have p := mul_le_mul_of_nonneg_left low (show 0 ≤ 2-b by linarith)
  have q := mul_le_mul_of_nonneg_left (full r a hr hh ha ha1) (sub_nonneg.mpr hab)
  have k : 0 < 2-a := by linarith only [ha1]
  apply le_of_mul_le_mul_left _ k
  linarith only [p, q]

#print axioms chord
#print axioms step
#print axioms independent
#print axioms localGrowth
#print axioms anchor
end
end IrvingLeather.Interval
