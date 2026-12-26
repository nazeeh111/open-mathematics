import Prophet58.BoundaryGeomArea

/-! Telescoping the secant estimate over integer rejection budgets. -/
namespace Prophet58.Geom
noncomputable section
set_option maxHeartbeats 700000

def squares (m b : ℕ) := ∑ i ∈ Finset.range b, (slope m (↑(i+1:ℕ)))^2

theorem squares_nn (m b : ℕ) : 0 ≤ squares m b :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem squares_succ (m b : ℕ) :
    squares m (b+1) = squares m b+(slope m (↑(b+1:ℕ)))^2 :=
  Finset.sum_range_succ _ _

theorem subtotal (m b : ℕ) {v : ℝ} (hv : 0 ≤ v) (hs : v ≤ 1)
    (e : (b:ℝ)=((m:ℝ)+2)*v^(m+1)) :
    ((m:ℝ)+2)*squares m b ≤ area m v := by
  induction b generalizing v with
  | zero =>
    have h := change m (le_refl (0:ℝ)) hv hs
    rw [area_zero,zero_pow (by omega : m+1 ≠ 0),sub_zero,sub_zero] at h
    simpa only [squares,Finset.range_zero,Finset.sum_empty,mul_zero] using
      (mul_nonneg (pow_nonneg hv (m+1)) (sq_nonneg (angle m v))).trans h
  | succ b ih =>
    have h : (b:ℝ) ≤ (m:ℝ)+2 := by
      have r := mul_le_of_le_one_right (show 0 ≤ (m:ℝ)+2 by positivity) (pow_le_one₀ (n:=m+1) hv hs)
      rw [Nat.cast_succ] at e
      linarith only [e,r]
    obtain ⟨u,hu,f,_⟩ := Pair.chart m (Nat.cast_nonneg _) h
    have a := ih hu.1 hu.2 f
    have d : ((m:ℝ)+2)*(v^(m+1)-u^(m+1)) = 1 := by
      rw [Nat.cast_succ] at e
      linarith only [e,f]
    have ord : u ≤ v := by
      apply le_of_not_gt
      intro lv
      have r := pow_le_pow_left₀ hv (le_of_lt lv) (m+1)
      linarith only [d,mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (m:ℝ)+2 by positivity) (sub_nonpos.mpr r)]
    have c := change m hu.1 ord hs
    rw [← slope_angle hv (by positivity) e, mul_pow] at c
    rw [squares_succ]
    linarith only [a,c,congrArg (fun z => z*(((m:ℝ)+2)*(slope m (↑(b+1:ℕ)))^2)) d]

theorem squares_bound (m : ℕ) :
    squares m (m+2) ≤ (5*((m:ℝ)+2)-3)/(((m:ℝ)+2)*((m:ℝ)+3)) := by
  have a := subtotal m (m+2) zero_le_one le_rfl (by push_cast;ring)
  rw [area_one,le_div_iff₀ (by positivity)] at a
  rw [le_div_iff₀ (by positivity)]
  linarith only [a]

end
end Prophet58.Geom
