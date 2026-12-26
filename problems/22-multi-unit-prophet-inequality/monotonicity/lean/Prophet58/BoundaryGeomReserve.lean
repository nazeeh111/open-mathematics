import Prophet58.BoundaryGeomSum

/-! A quadratic bound on the cost of freezing the jump sizes.
The sign of t may be chosen separately for the two comparisons. -/
namespace Prophet58.Geom
noncomputable section
set_option maxHeartbeats 1200000

def reserve (q c t b x v : ℝ) :=
  (x-v+t/4)^2 + c*(1+x^2+b*q)

def fund (m : ℕ) (q t : ℝ) (b : ℕ) (x v : ℝ) :=
  reserve q (2*q*squares m b) t b x v

theorem afford (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (t : ℝ) (b : ℕ) (x v : ℝ) :
    max 0 (t*(x-v)) ≤ fund m q t b x v := by
  unfold fund reserve
  have a := squares_nn m b
  refine le_add_of_le_of_nonneg (max_le (sq_nonneg _) ?_) (by positivity)
  linarith only [sq_nonneg (x-v-t/4)]

private theorem step {q u c d b g h x : ℝ} (v t : ℝ)
    (hc : 0 ≤ c) (hp : 0 ≤ u) (hu : u ≤ q) (hb : q ≤ 1) (hl : 0 ≤ g)
    (hr : g ≤ 1) (ha : q*(g-h)^2 ≤ (c-d)*(1+(x+u*g)^2+b*q)) :
    mix u (reserve q c t (b+1) (x-(1-u)*g) (v-(1-u)*h))
      (reserve q d t b (x+u*g) (v+u*h)) ≤ reserve q c t (b+1) x v := by
  have z : u*g^2 ≤ q := (mul_le_of_le_one_right hp (pow_le_one₀ hl hr)).trans hu
  have k := mul_nonneg hc (sub_nonneg.mpr z)
  have ell := (mul_le_mul_of_nonneg_right hu (sq_nonneg (g-h))).trans ha
  have r := mul_nonneg (sub_nonneg.mpr (hu.trans hb))
    (add_nonneg k (sub_nonneg.mpr ell))
  unfold reserve mix
  linarith only [r]

theorem cover {m b : ℕ} {q p w : ℝ} (hp : 0 ≤ p) (hc : p ≤ q) (hq : q ≤ 1)
    (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) (hb : b+1 ≤ m+2) (v t : ℝ) :
    mix p (fund m q t (b+1) (w-↑(b+1:ℕ)) (v-(1-p)*model m (b+1)))
      (fund m q t b (feedback m w-b) (v+p*model m (b+1))) ≤
    fund m q t (b+1) (req p w (feedback m w)-↑(b+1:ℕ)) v := by
  let x := req p w (feedback m w)-↑(b+1:ℕ)
  have l : x-(1-p)*innovation m w=w-↑(b+1:ℕ) := by
    unfold x innovation; rw [req_left]; ring
  have a : x+p*innovation m w=feedback m w-b := by
    unfold x innovation; rw [req_right,Nat.cast_succ]; ring
  have q0 := hp.trans hc
  have cost := local_error hw hu hb
  have g := innovation_range hw hu
  change _ ≤ fund m q t (b+1) x v
  rw [← l,← a]
  unfold fund
  rw [Nat.cast_succ]
  apply step v t (mul_nonneg (by positivity) (squares_nn _ _)) hp hc hq g.1 g.2
  rw [squares_succ,a]
  have k := mul_nonneg (show 0 ≤ 2*q*(slope m (↑(b+1:ℕ)))^2 by positivity)
    (show 0 ≤ (b:ℝ)*q by positivity)
  linarith only [mul_le_mul_of_nonneg_left cost q0,k]

end
end Prophet58.Geom
