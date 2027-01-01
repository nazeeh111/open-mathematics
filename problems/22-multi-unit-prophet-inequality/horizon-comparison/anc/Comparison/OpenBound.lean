import Comparison.MovingScale

/-! Apply the first-frame argument at zero slack, or use the strict
stopped estimate to obtain a positive numerical separation. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200

variable {k m j : ℕ} {s μ C B t D : ℝ}

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Opening.compare (a : Opening k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    (cal : Calibration k m) (low : 0 ≤ D)
    (cash : B+sumFee (Support.price k m j s μ) cal.t < deficit cal.t-D) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  let ε := (deficit cal.t-D-(B+sumFee (Support.price k m j s μ) cal.t))/2
  have e : 0 < ε := half_pos (sub_pos.mpr cash)
  obtain ⟨U,r,cap⟩ := a.available R e
  have v := r.comparison ν ν' cal (saving:=D+ε)
    (fun x hx => by linarith only [cap x hx,show 2*ε=deficit cal.t-D-
      (B+sumFee (Support.price k m j s μ) cal.t) by unfold ε;ring])
    (add_nonneg low e.le)
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_add_of_pos_right D e) (by positivity)) v

theorem Opening.original (a : Opening k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (deg : j ≤ m+1) (low : 0 ≤ D)
    (paid : B*s + Support.factor (k+1) (m+2) μ j *
      ((1 - Moment.estimate (k+1) (m+2) / (k+1))*moment k m j) ≤
      s*(Moment.estimate (k+1) (m+2)-D)) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨cal⟩ := calibration k m
  apply a.compare ν ν' R cal low
  rw [Support.total_price,← lt_sub_iff_add_lt',div_lt_iff₀ a.scale]
  have free := a.nonneg
  have f : 0 ≤ Support.factor (k+1) (m+2) μ j := by unfold Support.factor;positivity
  have bound := (pay_bound cal deg).trans
    (mul_le_mul_of_nonneg_right (Support.val_cap cal hk hm) (moment_positive k m j).le)
  have l := mul_le_mul_of_nonneg_left bound f
  have r := mul_lt_mul_of_pos_left (Moment.verified_bound hk hm cal) a.scale
  linarith only [l,r,paid]

theorem Opening.weak (a : Opening k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    (cal : Calibration k m)
    (cash : B+sumFee (Support.price k m j s μ) cal.t ≤ deficit cal.t) :
    seededValue ν' (k+1) (k+m+3) ≤ seededValue ν (k+1) (k+m+2) := by
  apply Prophet58.Encounter.weak ν ν' cal
  apply affordable cal
  intro L
  rw [sub_zero]
  by_contra! h
  let z := bill L m cal.t (k+1) (m+2) - mean L * deficit cal.t
  have hp : 0 < z := sub_pos.mpr h
  have mp : 0 < mean L := L.positive
  let ε := z / (2*mean L)
  have ep : 0 < ε := by unfold ε;positivity
  obtain ⟨U,r,cap⟩ := a.available R ep
  obtain ⟨x,hx,v⟩ := r.bound L cal.fit cal.valid le_rfl
  have f : lowered m (m+2) U (level L (k+1) (m+2)) x = U (m+2) x := by
    unfold lowered
    push_cast
    ring
  rw [f] at v
  have w := cap x ⟨hx.1,hx.2.trans (extent L _ _).2⟩
  have eq : 2*mean L*ε=z := mul_div_cancel₀ _ (by positivity)
  dsimp only [z] at eq hp
  linarith only [hp,eq,v,mul_le_mul_of_nonneg_left w mp.le,
    mul_le_mul_of_nonneg_left cash mp.le]

#print axioms Opening.weak
#print axioms Opening.original
end
end Prophet58.Encounter.Wait
