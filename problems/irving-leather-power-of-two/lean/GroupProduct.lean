import GroupOne

/-! Product comparisons for the three windows, including the step to larger sizes. -/

namespace IrvingLeather.Groups
set_option maxHeartbeats 2400000

lemma unit_gap (a c : Cell) : (a.x-c.x)^2 ≤ 1 := by
  linarith only [mul_nonneg (show 0 ≤ 1+a.x-c.x by linarith only [a.lo,c.hi])
    (show 0 ≤ 1-a.x+c.x by linarith only [a.hi,c.lo])]

def component (a y c v : Cell) :=
  (w a y + w c v)/2 + ((a.x-c.x)^2 + (y.x-v.x)^2)/2

def income (a y c v : Cell) :=
  (g (w a y) + g (w c v))/2 + (a.x-c.x)^2 + (y.x-v.x)^2

lemma component_le (a y c v : Cell) :
    income a y c v ≤ g (component a y c v) := by
  let s := (w a y + w c v)/2
  let e := ((a.x-c.x)^2 + (y.x-v.x)^2)/2
  have he : 0 ≤ e := by
    unfold e
    linarith only [sq_nonneg (a.x-c.x),sq_nonneg (y.x-v.x)]
  have h : 0 ≤ R - s - e/2 - 2 := by
    have t := wc a y
    have u := wc c v
    unfold cap at t u
    unfold R s e
    linarith only [t,u,unit_gap a c,unit_gap y v]
  have hstep : g s + 2*e ≤ g (s+e) := by
    unfold g
    linarith only [mul_nonneg he h]
  have avg : (g (w a y) + g (w c v))/2 ≤ g s := by
    unfold g s
    linarith only [sq_nonneg (w a y - w c v)]
  change income a y c v ≤ g (s+e)
  unfold income
  unfold e at hstep
  unfold e
  linarith only [avg,hstep]

lemma product_le (x y v w : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : x ≤ v) (hw : y ≤ w) :
    x*y ≤ v*w := mul_le_mul hv hw hy (hx.trans hv)

theorem aggregate (a y c v d h f k : Cell) (U V : ℚ)
    (U0 : 0 ≤ U) (V0 : 0 ≤ V)
    (hu : U ≤ R - component a y c v)
    (hv : V ≤ R - component d h f k) :
    income a y c v + income d h f k ≤ R^2 - U*V := by
  have left := component_le a y c v
  have right := component_le d h f k
  unfold g at left right
  linarith only [product_le U V _ _ U0 V0 hu hv, left, right,
    sq_nonneg (component a y c v - component d h f k)]

lemma next_ratio (r : ℚ) (hr : 272/100 ≤ r) : 272/100 ≤ 3 - 2/r^2 := by
  have h : 0 < r := by linarith only [hr]
  have h2 : 2/r^2 ≤ 28/100 := by
    apply (div_le_iff₀ (pow_pos h 2)).mpr
    linarith only [hr,sq_nonneg (r - 272/100)]
  linarith only [h2]

theorem middle (r a c x y U V : ℚ) (hr : 272/100 ≤ r)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (U0 : 0 ≤ U) (V0 : 0 ≤ V)
    (hu : U ≤ r - 2/5*(a+c)) (hv : V ≤ r - 2/5*(x+y)) :
    (1-(1-a)*(1-x)) + (1-(1-c)*(1-y)) +
      (a+c+x+y)/125 + 21/25*(a*x+c*y) ≤ r^2-U*V := by
  have t : 0 ≤ a+c+x+y := by linarith only [a0,c0,x0,y0]
  linarith only [product_le U V _ _ U0 V0 hu hv,
    mul_nonneg (sub_nonneg.mpr hr) t,
    mul_nonneg a0 (sub_nonneg.mpr y1),mul_nonneg y0 (sub_nonneg.mpr a1),
    mul_nonneg c0 (sub_nonneg.mpr x1),mul_nonneg x0 (sub_nonneg.mpr c1)]

theorem propagate (r d a c : ℚ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h₁ : a ≤ r-d) (h₂ : c ≤ r) :
    r*d ≤ r^2-a*c := by
  have pp := product_le a c _ _ ha hc h₁ h₂
  linarith only [pp]

#print axioms aggregate
#print axioms next_ratio
#print axioms middle
#print axioms propagate
end IrvingLeather.Groups
