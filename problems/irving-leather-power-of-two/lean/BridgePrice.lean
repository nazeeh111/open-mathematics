import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Transferring boundary estimates at a layer of disjoint crossing events.
All numerical comparisons are over the rationals. No bound on the
number of ideals of any history is declared as an axiom. -/
namespace IrvingLeather.Bridge
set_option maxHeartbeats 1600000

def up (a b : ℚ) := a + 5/12*b

/-- The additional choices when one swap is omitted and both sides
have a nonempty demand. -/
theorem both {a b c d : ℚ} (b0 : 0 ≤ b) (ba : b ≤ a)
    (d0 : 0 ≤ d) (dc : d ≤ c) :
    a*c + b*d ≤ up a b * up c d := by
  unfold up
  linarith only [mul_nonneg (sub_nonneg.mpr ba) d0, mul_nonneg b0 (sub_nonneg.mpr dc),
    mul_nonneg b0 d0]

/-- A nondemanded sibling has an allowance Y for the square of
its unrestricted count y. Bound its two coefficients separately. -/
theorem sibling {y Y : ℚ} (y0 : 0 ≤ y) (hi : y ≤ 1)
    (a : y^2 ≤ Y) (b : 11/25 + y^2/2 ≤ Y) :
    12*y*(y+25/67) ≤ 17*Y ∧ 144*(y+25/67)^2 ≤ 289*Y := by
  constructor
  · by_cases h : y ≤ 60/67
    · linarith only [b,h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 60/67+y by linarith)]
    · linarith only [a,mul_nonneg (show 0 ≤ y-60/67 by linarith) y0,sq_nonneg y]
  · linarith only [b,hi,sq_nonneg (y-1)]

theorem single_side {a b y Y : ℚ} (b0 : 0 ≤ b) (ba : b ≤ a)
    (y0 : 0 ≤ y) (hi : y ≤ 1) (u : y^2 ≤ Y) (l : 11/25 + y^2/2 ≤ Y) :
    (a*y+25/67*b)^2 ≤ (up a b)^2 * Y := by
  have e := sibling y0 hi u l
  have g := sub_nonneg.mpr ba
  unfold up
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right e.1 (mul_nonneg g b0),
    mul_le_mul_of_nonneg_right e.2 (sq_nonneg b)]

theorem charge {a b : ℚ} (b0 : 0 ≤ b) (ahi : a ≤ 81) (bhi : b ≤ 30) :
    (up a b)^2-a^2 ≤ 8725/4 := by
  have cap : b^2 ≤ 30^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr bhi) (show 0 ≤ 30+b by linarith)]
  unfold up
  linarith only [cap,mul_le_mul_of_nonneg_right ahi b0,bhi]

/-- The inequality applied to one pair of children in the induction.
The coefficients are allowed to differ at a missing block. -/
theorem pair_bound {a b x y : ℚ}
    (apos : 97/100 ≤ a) (amax : a ≤ 1)
    (bpos : 97/100 ≤ b) (bmax : b ≤ 1)
    (x0 : 0 ≤ x) (xa : x ≤ a) (y0 : 0 ≤ y) (yb : y ≤ b) :
    97/200*((a^2-x^2)+(b^2-y^2)) ≤ a*b-x*y := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have ea : 0 ≤ a^2-x^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr xa) (show 0 ≤ a+x by linarith)]
  have eb : 0 ≤ b^2-y^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr yb) (show 0 ≤ b+y by linarith)]
  have g : (97/100)*a*b ≤ b^2 := by
    linarith only [mul_le_mul_of_nonneg_right
      (show (97/100)*a ≤ b by linarith) b0.le]
  have h : (97/100)*a*b ≤ a^2 := by
    linarith only [mul_le_mul_of_nonneg_right
      (show (97/100)*b ≤ a by linarith) a0.le]
  apply le_of_mul_le_mul_left _ (mul_pos a0 b0)
  linarith only [mul_le_mul_of_nonneg_right g ea, mul_le_mul_of_nonneg_right h eb,
    sq_nonneg (b*x-a*y)]

theorem residual {z r v : ℚ} (rv : 53/20 ≤ r) (vp : 0 ≤ v) (hi : v ≤ 2)
    (lo : 41/200*v ≤ z) (zr : z ≤ r) :
    v ≤ z*(2*r-z) := by
  have small : 0 ≤ 2*r-z-41/200*v := by linarith
  have pass := mul_nonneg (sub_nonneg.mpr lo) small
  have help := mul_nonneg (show 0 ≤ 2*r-41/200*v-489/100 by linarith) vp
  linarith only [pass,help,vp]

theorem lift {r a x c d u v : ℚ} (ra : 53/20 ≤ r*a)
    (x0 : 0 ≤ x) (r0 : 0 < r)
    (v0 : 0 ≤ v) (v2 : v ≤ 2) (vu : v ≤ u)
    (gain : r*(a-x) ≥ 97/200*u-(14/25)/2*u)
    (c0 : 0 ≤ 1-c) (d0 : 0 ≤ 1-d)
    (budget : (1-c)+(1-d) ≤ 14/25*v) :
    x ≤ a ∧ 1-c*d ≤ 14/25*r^2*(a^2-x^2) := by
  have lo : 41/200*v ≤ r*(a-x) := by linarith
  have hi : r*(a-x) ≤ r*a := by linarith only [mul_nonneg r0.le x0]
  have e := residual ra v0 v2 lo hi
  constructor
  · apply le_of_mul_le_mul_left _ r0
    linarith
  · linarith only [e, budget,mul_nonneg c0 d0]

/-- A uniform allowance on both small and large nondemanded parts. -/
theorem allowance {y Y t : ℚ}
    (h : 1-(14/25)*(1-y^2) ≤ Y) (y0 : 0 ≤ y) (hi : y ≤ 1)
    (r : 68/25 ≤ t) :
    y^2 ≤ Y ∧ 11/25 + y^2/2 ≤ Y ∧ 1/t ≤ 25/67 := by
  have tt : 0 < t := by linarith
  refine ⟨?_,?_,(div_le_iff₀ tt).mpr ?_⟩
  · linarith only [h,mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+y by linarith)]
  · linarith only [h,sq_nonneg y]
  · linarith

#print axioms allowance
#print axioms both
#print axioms single_side
#print axioms charge
#print axioms pair_bound
#print axioms lift
end IrvingLeather.Bridge
