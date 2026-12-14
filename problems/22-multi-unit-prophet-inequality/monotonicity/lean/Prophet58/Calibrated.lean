import Prophet58.Sharp
import Prophet58.Limit

/-!
Unconditional law-level transfer and entropy inequality at the true
longer infimum. The remaining quantitative estimate is a bound on
the difference between the deficit and deletion cost.
-/

namespace Prophet58
noncomputable section
open Set Real

/-- The local numerical arguments can all be applied to this same tree. -/
structure Calibration (k m : ℕ) where
  p : ℝ
  support : p ∈ Ioo (0:ℝ) 1
  J : Functional
  schedule : Schedule p (k+1) (m+2) J
  pool : Pooled k m (val (k+1) (k+m+3)) J
  t : Tree
  fit : Fits (k+1) (m+2) t
  valid : Valid (m+2:ℝ) p (feedback m) (m+2) (m+2:ℝ) t
  allocated : Allocated m t J
  prices : Priced p (m+2) t J

theorem calibration (k m : ℕ) : Nonempty (Calibration k m) := by
  obtain ⟨p,hp,J,s,h⟩ := Threshold.pooled_schedule k m
  obtain ⟨t,ht,hv,a,u⟩ := mark s hp.2 m (show 0 ≤ (m+2:ℝ) by positivity) le_rfl
  exact ⟨⟨p,hp,J,s,h,t,ht,hv,a,u⟩⟩

namespace Calibration
variable {k m : ℕ} (C : Calibration k m)

theorem exact_deficit : deficit C.t = (k+1:ℝ)*(1-val (k+1) (k+m+3)) :=
  (exact_masses C.allocated C.fit C.pool).1

theorem reward (L : Law) :
    ((m:ℝ)+2)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
      mean L * (deficit C.t - cost (m+2) C.t)
    ≤ (m+2:ℝ)*online L (k+m+2) (k+1) :=
  split_reward L C.fit C.valid C.allocated C.pool

theorem tilt (s u : ℝ) :
    -log (stoppedMoment (rate k m) s (forcePrice (rate k m) u) (k+1) (m+2)) -
      info k m ≤ (s+u-info k m/(k+1:ℝ))*deficit C.t := by
  have h := stopped_bound C.allocated C.valid C.fit C.pool s u
  rwa [reference_eq C.fit (by omega)] at h

theorem comparison :
    let z := deficit C.t - cost (m+2) C.t
    val (k+1) (k+m+3) + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤
      val (k+1) (k+m+2) :=
  val_from_allocation C.fit C.valid C.allocated C.pool

theorem positive_margin (h : scale k m / 1000 ≤ deficit C.t - cost (m+2) C.t) :
    requested (k+1) (k+m+2) ≤ val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  rw [normalize,le_sub_iff_add_le,add_comm]
  apply le_trans _ C.comparison
  apply add_le_add le_rfl
  have hu : 0 ≤ scale k m / 1000 := by unfold scale; positivity
  have he : (m+2:ℝ) ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    nlinarith [show 0 ≤ (m:ℝ) by positivity, show 0 ≤ (k:ℝ) by positivity]
  exact le_min (div_le_div_of_nonneg_right h (by positivity))
    ((div_le_div_of_nonneg_left hu (by positivity) he).trans
      (div_le_div_of_nonneg_right h (by positivity)))

end Calibration

/-- There are no label, optimizer, law or policy hypotheses here. -/
theorem simultaneous_transfer (k m : ℕ) :
    ∃ C : Calibration k m,
      (∀ L : Law, ((m:ℝ)+2)*val (k+1) (k+m+3)*prophet L (k+m+2) (k+1) +
        mean L * (deficit C.t - cost (m+2) C.t)
        ≤ (m+2:ℝ)*online L (k+m+2) (k+1)) ∧
      (∀ s u : ℝ,
        -log (stoppedMoment (rate k m) s (forcePrice (rate k m) u) (k+1) (m+2))
        - info k m ≤ (s+u-info k m/(k+1:ℝ))*deficit C.t) ∧
      (let z := deficit C.t - cost (m+2) C.t
       val (k+1) (k+m+3) + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤
         val (k+1) (k+m+2)) := by
  obtain ⟨C⟩ := calibration k m
  exact ⟨C,C.reward,C.tilt,C.comparison⟩

end
end Prophet58
