import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Planar and homogeneous computations for the pendant-cycle construction.
The affine frames are local. Their correspondence to each cyclic order
of the polytope, the subpolygon tilings, and the gluing are in the paper.
-/
namespace RimAngles
set_option maxHeartbeats 1200000

/-- In coordinates x = (0,0), y = (1,0), z = (0,1), the tip (u,v)
is across xy. The angle at y is convex in the link of x if u+v<1,
and that at x is convex in the link of y if u>0. -/
theorem choose (u v : ℝ) (h : v < 0) : u + v < 1 ∨ 0 < u := by
  by_cases a : u ≤ 0
  · left
    linarith
  · exact .inr (lt_of_not_ge a)

/-- The open segments from z to C and from x to y meet in projection. -/
theorem crossing {u v : ℝ} (a : v < 0) (b : u + v < 1) (c : 0 < u) :
    ∃ r s : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧
      r = s*u ∧ 0 = (1-s) + s*v := by
  have h : 0 < 1-v := by linarith
  refine ⟨u/(1-v),1/(1-v),div_pos c h, (div_lt_one h).mpr (by linarith),
      div_pos one_pos h, (div_lt_one h).mpr (by linarith), ?_, ?_⟩
  · field_simp
  · field_simp

/-- Barycentric coefficients on y,z,C. The first is zero exactly
at alignment on the diagonal zC. -/
theorem closedEar {u v : ℝ} (a : v < 0) (b : u ≤ 0) :
    ∃ i j k : ℝ, 0 ≤ i ∧ 0 < j ∧ 0 < k ∧ i+j+k=1 ∧
      i+k*u=0 ∧ j+k*v=0 ∧ (i=0 ↔ u=0) := by
  have h : 0 < 1-u-v := by linarith
  refine ⟨-u/(1-u-v),-v/(1-u-v),1/(1-u-v),
      div_nonneg (neg_nonneg.mpr b) h.le, div_pos (neg_pos.mpr a) h, div_pos one_pos h,
      ?_,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp
  · simp [div_eq_zero_iff, ne_of_gt h]

/-- In the frame at y along yx and yw the diagonal to z=(a,b)
has both coordinates positive. -/
theorem beyond {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : v < 0) (hq : 0 ≤ a*v-b*u) : u < 0 := by
  by_contra h
  have s := mul_nonneg hb.le (le_of_not_gt h)
  have t := mul_neg_of_pos_of_neg ha hc
  linarith

/-- A full flat run at a four-sided face propagates the strict
support inequality to the next tip. D=(1-t)C+tE in projection. -/
theorem extension {c d e t : ℝ} (a : c ≤ 0) (b : 0 < d) (l : 0 < t)
    (r : t < 1) (w : d = (1-t)*c+t*e) : 0 < e := by
  by_contra h
  have u := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r.le) a
  have v := mul_nonpos_of_nonneg_of_nonpos l.le (le_of_not_gt h)
  linarith

/-- If a collinear chain has both end sites in one closed
half-plane, the full chain lies there. -/
theorem sameSide {a b t : ℝ} (x : a ≤ 0) (y : b ≤ 0)
    (u : 0 ≤ t) (v : t ≤ 1) : (1-t)*a + t*b ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr v) x)
    (mul_nonpos_of_nonneg_of_nonpos u y)

/-- Last point of a ray. If an open segment has projected crossing
parameter r and depth ratio t to the boundary edge, it has the indicated
convex coordinates on the cone triangle, strictly positive when t<1. -/
theorem lift {r t : ℝ} (a : 0 < r) (b : r < 1) (u : 0 < t) (v : t ≤ 1) :
    0 ≤ 1-t ∧ 0 < t*(1-r) ∧ 0 < t*r ∧
    (1-t) + t*(1-r) + t*r = 1 ∧ (1-t = 0 ↔ t = 1) := by
  exact ⟨sub_nonneg.mpr v,mul_pos u (sub_pos.mpr b),mul_pos u a,by ring,
    by constructor <;> intro <;> linarith⟩

#print axioms choose
#print axioms crossing
#print axioms closedEar
#print axioms beyond
#print axioms extension
#print axioms sameSide
#print axioms lift
end RimAngles
