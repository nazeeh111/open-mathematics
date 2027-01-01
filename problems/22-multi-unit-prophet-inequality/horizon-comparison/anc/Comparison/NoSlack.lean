import Comparison.FromClock

/-! At zero slack keep the minimizing split fixed as the partition
changes. Take the limit of the inequalities on its cost, before
passing to either infimum. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400

variable {k m : ℕ} {fee W : ℝ → ℝ} {D B t : ℝ}

theorem reachable.bound (q : reachable m fee B t W)
    (first : ((m:ℝ)+2)*t=1) (low : 0 ≤ D)
    (line : ∀ y ∈ Icc (0:ℝ) 1, W y=D*y)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p ≤ (1-p)*D+fee p)
    (C : Calibration k m) (L : Law) :
    bill L m C.t (k+1) (m+2) ≤ mean L * (B+sumFee fee C.t) := by
  by_contra! h
  let a := bill L m C.t (k+1) (m+2) - mean L * (B+sumFee fee C.t)
  have ap : 0 < a := sub_pos.mpr h
  have mp : 0 < mean L := L.positive
  let ε := a / (2*mean L)
  have ep : 0 < ε := by unfold ε;positivity
  obtain ⟨c,n,T,V,F,f⟩ := (q ε ep).realize first low line free price
  obtain ⟨x,hx,v⟩ := f.ready.bound L C.fit C.valid le_rfl
  have cap := c.mono (m+1) (fun i => f.max i x
    ⟨hx.1,hx.2.trans (extent L _ _).2⟩) n
  rw [Clock.const] at cap
  have r : lowered m (m+2) (actual c V n) (level L (k+1) (m+2)) x =
      steps c V n (m+1) x := by
    unfold lowered
    rw [actual]
    push_cast
    ring
  rw [r] at v
  change steps c V n (m+1) x ≤ B+ε at cap
  have eq : 2*mean L*ε=a := mul_div_cancel₀ _ (by positivity)
  dsimp only [a] at eq ap
  linarith only [ap,eq,v,mul_le_mul_of_nonneg_left cap mp.le]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem reachable.weak (q : reachable m fee B t W)
    (first : ((m:ℝ)+2)*t=1) (low : 0 ≤ D)
    (line : ∀ y ∈ Icc (0:ℝ) 1, W y=D*y)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p ≤ (1-p)*D+fee p)
    (C : Calibration k m) (h : B+sumFee fee C.t ≤ deficit C.t) :
    seededValue ν' (k+1) (k+m+3) ≤ seededValue ν (k+1) (k+m+2) := by
  apply Prophet58.Encounter.weak ν ν' C
  apply affordable C
  intro L
  rw [sub_zero]
  exact (q.bound first low line free price C L).trans
    (mul_le_mul_of_nonneg_left h L.positive.le)

#print axioms reachable.weak
end
end Prophet58.Encounter.Wait
