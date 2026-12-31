import Comparison.RailMix

/-! Convert the control ordinates into valid bounds on differences
between two times, including the case that straddles a knot. -/
namespace Prophet58.Support.Delay
noncomputable section
open Set Curve
set_option maxHeartbeats 3300000
set_option maxRecDepth 4700

variable {n P X Y L R Z h t a b c m y : ℝ}

theorem SliceData.Covers.rightBound (d : SliceData.Covers n P X Y L R Z)
    (lo : 0 ≤ h) (hi : h ≤ 1/n) :
    n*Z ≤ avg (1-h/2) X Y := by
  rcases le_total X Y with e|e
  · exact d.endHigh.trans (rising e (by linarith only [hi]))
  have w := d.endLow
  unfold avg
  linarith only [w,mul_nonneg lo (sub_nonneg.mpr e)]

theorem prior_line (d : SliceData.Covers n P (2*(b-a)) (2*(c-b)) L R Z)
    (lo : 0 ≤ h) (hi : h ≤ 1) :
    h*Z ≤ c - quad (1-h/n) a b c := by
  have p : 0 < n := by linarith only [d.pos]
  have v := d.rightBound (div_nonneg lo p.le) (div_le_div_of_nonneg_right hi p.le)
  have r := mul_le_mul_of_nonneg_left v (div_nonneg lo p.le)
  rw [← mul_assoc,div_mul_cancel₀ _ p.ne'] at r
  refine r.trans_eq ?_
  rw [← difference]
  simp [quad,avg]

theorem slope (d : SliceData.Covers n P (2*(b-a)) (2*(c-b)) L R Z)
    (ht : t ∈ Icc (0:ℝ) 1) (lo : 0 < h) (hi : h ≤ 1)
    (front : h ≤ n*t → y = quad (t-h/n) a b c)
    (back : n*t ≤ h → (h-n*t)*P ≤ a-y) :
    h*avg t L R ≤ quad t a b c - y := by
  have p : 0 < n := by linarith only [d.pos]
  have e : h/n ∈ Ioc (0:ℝ) (1/n) :=
    ⟨div_pos lo p,(div_le_div_iff_of_pos_right p).mpr hi⟩
  have w : h/n*avg t (n*L) (n*R) = h*avg t L R := by
    unfold avg
    field_simp
    ring
  rw [← w]
  apply d.floor.bound ht e
  · intro v
    exact front (by rw [mul_comm]; exact (div_le_iff₀ p).mp v)
  intro v
  rw [show (h/n-t)*(n*P) = (h-n*t)*P by field_simp;ring]
  exact back (by rw [mul_comm]; exact (le_div_iff₀ p).mp v)

end
end Prophet58.Support.Delay
