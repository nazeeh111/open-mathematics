import Comparison.CapacityTransfer
import Comparison.CornerBill

/-! A common fraction of the power price can be removed on a
rectangle of budgets. The endpoint checks themselves imply that
the loss strictly exceeds the base cost used to justify the refund. -/
namespace Prophet58.Capacity
open MeasureTheory IID Channel Affine Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500

variable {k m r j P : ℕ} {A B L U s F μ θ : ℝ}

theorem refunded (v : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (deg : j ≤ m+1) (q : 0 ≤ μ) (high : θ ≤ 1)
    (tail : θ ≤ Calibration.betaTail (k+j+1) (m+1-j) v.p) (r : ℕ) :
    sumFee (Support.price k m j 1 (inUnits r k j μ)) v.t ≤
      Support.factor (k+1) (m+2) (inUnits r k j (μ*(1-θ))) j *
      ((1-Moment.estimate (k+1) (m+2)/(k+1))*moment k m j) := by
  have vv : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun R => div_nonneg (online_nonnegative _ _ _)
      (R.positive.le.trans (prophet_min R _ _)))
  have nn : 0 ≤ Support.factor (k+1) (m+2) (inUnits r k j μ) j := by
    unfold Support.factor inUnits
    positivity
  have z := (moment_positive k m j).le
  have w := (pay_truncated v deg).trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left tail 1) (mul_nonneg vv z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Support.val_cap v hk hm) z) (sub_nonneg.mpr high)))
  rw [Support.total_price,div_one]
  refine (mul_le_mul_of_nonneg_left w nn).trans_eq ?_
  unfold Support.factor inUnits
  ring

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {g : Grid} {h z : ℤ} {start : StartData} {X : List Block} {ls : List Interval}

theorem Span.use_credit (c : Span (r+1) ((g.μ/g.S)*(1-θ)) P (money g h z) s A B L U g.j)
    (b : Budget g r m) (e : Integer.valid g start h z X ls = true)
    (kl : A ≤ (k:ℝ)+1) (ku : (k:ℝ)+1 ≤ B) (hk : 5 ≤ k+1)
    (p : 18 ≤ P) (pm : P ≤ m+2) (deg : g.j+1 ≤ P) (sp : 0 ≤ s)
    (high : θ ≤ 1)
    (tail : ∀ w : Calibration k m, money g h z < deficit w.t →
      θ ≤ Calibration.betaTail (k+g.j+1) (m+1-g.j) w.p) :
    size (k+1) (m+2)*s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨v⟩ := calibration k m
  obtain ⟨a,w⟩ := change_reference b e k
  have nn := div_nonneg b.size.mp b.size.sp.le
  have q := mul_nonneg nn (sub_nonneg.mpr high)
  have cap := c.settle q kl ku hk p pm deg sp
  rw [mul_one,one_mul] at cap
  have d := Moment.verified_bound (by omega : 4 ≤ k+1) (by omega : 4 ≤ m+2) v
  have seq := mul_nonneg (size_pos (by positivity : 0 < (k:ℝ)+1)
    (by positivity : 0 < (m:ℝ)+2)).le sp
  have cash : money g h z < deficit v.t := by
    have rate := estimate_cap (show 4 ≤ (k:ℝ)+1 by exact_mod_cast (by omega : 4 ≤ k+1))
      (show 0 < (m:ℝ)+2 by positivity)
    have n : 0 ≤ Support.factor (k+1) (m+2) (inUnits r k g.j (g.μ/g.S*(1-θ))) g.j := by
      have a₀ := sub_nonneg.mpr high
      unfold Support.factor inUnits
      positivity
    linarith only [cap,d,seq,mul_nonneg n (mul_nonneg rate (moment_positive k m g.j).le)]
  have f := refunded v (by omega) (by omega) (by omega) nn high (tail v cash) r
  exact a.compare ν ν' w v seq (by linarith only [f,cap,d])

variable {cut : Cut} {i l w : ℕ}

theorem Cut_credit (v : cut.ok i l j S w S = true) (pos : 0 < cut.b)
    (kl : k ≤ i) (ml : m ≤ l) (deg : j ≤ m+1) (cost : 0 ≤ F)
    (low : (w:ℝ)/S ≤ F) (cal : Calibration k m) (h : F < deficit cal.t) :
    (cut.credit:ℝ)/S ≤ Calibration.betaTail (k+j+1) (m+1-j) cal.p := by
  apply Cut.share cal v pos kl ml deg
  · rw [div_self S_pos.ne']
    have d := cost.trans h.le
    rw [cal.exact_deficit] at d
    have p : 0 < (k:ℝ)+1 := by positivity
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right d p
  rw [div_self S_pos.ne',mul_one]
  exact lt_of_le_of_lt low h

#print axioms Span.use_credit
#print axioms Cut_credit
end
end Prophet58.Capacity
