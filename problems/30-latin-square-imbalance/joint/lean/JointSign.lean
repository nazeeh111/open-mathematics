import Balance

/- The strict and tied comparison at two folded points.  The sawtooth
   is multiplied by 2*m.  The threshold is put on the increasing
   branch using the two possible signs of its argument. -/
namespace Balance.Joint

def saw (m x : ℤ) : ℤ := if x%m = 0 then 0 else 2*(x%m) - m

def cmp (m y z : ℤ) : ℤ :=
  if y > min z (m-z) then m else if y = min z (m-z) then 0 else -m

lemma saw_grid {m x : ℤ} (hx : 0 ≤ x) (hu : x < m) :
    saw m x = if x = 0 then 0 else 2*x - m := by
  simp only [saw, Int.emod_eq_of_lt hx hu]

lemma saw_period (m x : ℤ) : saw m (x+m) = saw m x := by simp [saw]

theorem sign_grid {m y z : ℤ}
    (hlo : 0 < y) (hhi : 2*y < m) (hz : 0 ≤ z) (ht : z < m) :
    cmp m y z + m - 4*y = saw m (z-y) - saw m (z+y) := by
  have h1 : saw m (z-y) = if z < y then 2*(z-y)+m else
        if z = y then 0 else 2*(z-y)-m := by
    by_cases h : z < y
    · rw [if_pos h, ← saw_period m (z-y), saw_grid (by omega) (by omega)]
      split <;> omega
    · rw [if_neg h, saw_grid (by omega) (by omega)]
      split_ifs <;> omega
  have h2 : saw m (z+y) = if z+y < m then 2*(z+y)-m else
        if z+y = m then 0 else 2*(z+y)-3*m := by
    by_cases h : z+y < m
    · rw [if_pos h, saw_grid (by omega) (by omega)]
      split <;> omega
    · have e : saw m (z+y) = saw m (z+y-m) := by
        simpa only [sub_add_cancel] using saw_period m (z+y-m)
      rw [if_neg h, e, saw_grid (by omega) (by omega)]
      split_ifs <;> omega
  rw [h1, h2]
  unfold cmp
  split_ifs <;> omega

theorem sign_reverse {m y z : ℤ}
    (hlo : 0 < y) (hhi : 2*y < m) (hz : 0 ≤ z) (ht : z < m) :
    cmp m y z + m - 4*y = -(saw m (z-(m-y)) - saw m (z+(m-y))) := by
  rw [show z+(m-y) = z-y+m by ring, saw_period,
      ← saw_period m (z-(m-y)), show z-(m-y)+m = z+y by ring, neg_sub]
  exact sign_grid hlo hhi hz ht

-- The correction is strictly increasing before any selection of ranks.
theorem warp_strict {n r x y a b : ℤ} (hr : r < n) (hxy : x < y) (hab : a ≤ b) :
    (n-r)*x+a < (n-r)*y+b := by
  have e := mul_pos (show 0 < n-r by omega) (show 0 < y-x by omega)
  rw [mul_sub] at e
  omega

#print axioms saw_grid
#print axioms saw_period
#print axioms sign_grid
#print axioms sign_reverse
#print axioms warp_strict

end Balance.Joint
