import Prophet58.RankCalibrated
import Prophet58.SkewMargin
import Prophet58.MomentData

/-! A single distribution on deletion ranks at each word. Its variation
is bounded at all budgets. The price tests all compare with the same
longer IID infimum. In the large-budget range we exhibit a strict gain. -/
namespace Prophet58.Rank
noncomputable section
open Real

variable {k m : ℕ}

def Comparison (k m : ℕ) (r : ℝ) (t : Tree) : Prop :=
  (∀ l, Path t l → Word (k+1) (m+2) l ∧
    (∑ i ∈ Finset.range (m+2), prob (m+2) t l i) = 1 ∧
    ∀ i, i < m+2 → 0 ≤ prob (m+2) t l i ∧
      Word (k+1) (m+1) (erase i (m+2) l)) ∧
  (cost (m+2) t / (m+2:ℝ) ≤ variation (m+2) t ∧
    variation (m+2) t ≤ 2*√((min (k+1) (m+2) : ℕ):ℝ)/(m+2:ℝ)) ∧
  ∀ q, 0 ≤ q → q ≤ 1 →
    r * Beta.capped q (k+m+3) (k+1) ≤ original q t ∧
    ∀ A, r * Beta.capped q (k+m+2) (k+1) +
      q*(deficit t - cost (m+2) t)/(m+2:ℝ) ≤ payoff (m+2) (k+1) t q A

theorem coupled (C : Calibration k m) :
    Comparison k m (IID.ratioInf (k+1) (k+m+3)) C.t := by
  exact ⟨probabilities (by omega) (legal C) C.fit,distance_bounds C,
    fun _ hq hu => ⟨long C hq hu,short C hq hu⟩⟩

theorem coupling (k m : ℕ) :
    ∃ C : Calibration k m, Comparison k m (IID.ratioInf (k+1) (k+m+3)) C.t := by
  obtain ⟨C⟩ := calibration k m
  exact ⟨C,coupled C⟩

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (k m : ℕ) :
    ∃ C : Calibration k m, Comparison k m (IID.seededValue ν (k+1) (k+m+3)) C.t := by
  rw [IID.seeded_original]
  exact coupling k m

theorem improvement (hl : 25 ≤ scale k m) :
    ∃ C : Calibration k m, Comparison k m (IID.ratioInf (k+1) (k+m+3)) C.t ∧
    ∀ q, 0 < q → q ≤ 1 → ∀ A,
      IID.ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+2) (k+1) +
        q*(59/10000*scale k m-144/1000)/(m+2:ℝ) < payoff (m+2) (k+1) C.t q A := by
  obtain ⟨C,h⟩ := coupling k m
  have e := Skew.margin Moment.Jet.checked C hl
  refine ⟨C,h,fun q hq hu A => ?_⟩
  refine lt_of_lt_of_le ?_ (short C hq.le hu A)
  exact add_lt_add_of_le_of_lt le_rfl
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left e hq) (by positivity))

end
end Prophet58.Rank
