import Prophet58.HeightInf
import Prophet58.PairComplete
import Prophet58.SkewFinal

/-! Finite ordinary laws strictly separating two infima. The hypothesis
on the drop is discharged for every two-choice horizon and for an
explicit infinite family covering every capacity at large horizons. -/
namespace Prophet58.Height
noncomputable section
open IID Threshold Real MeasureTheory

def Witness (k t : ℕ) (B : ℝ) :=
  ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
    score k (t+1) D.law < ratioInf k t

variable {k t : ℕ} {B : ℝ}

theorem witness (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (gap : error k (t+1) B < ratioInf k t - ratioInf k (t+1)) :
    Witness k t B := finite_sample hk (Nat.lt_succ_of_le ht) hb gap

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (w : Witness k t B) :
    ∃ D : Sample, Within B D.law ∧
      sSup (seededRewards ν D.law (t+1) k) /
        (∫ x, sSup (topKSums x k) ∂draws D.law (t+1)) < seededValue ν k t := by
  obtain ⟨D,h,g⟩ := w
  exact ⟨D,sample_within D h,by rw [score_seeded,seeded_original]; exact g⟩

theorem strict_under_cap (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B) (w : Witness k t B) :
    cappedInf k (t+1) B < ratioInf k t ∧ cappedInf k (t+1) B < cappedInf k t B := by
  obtain ⟨D,h,g⟩ := w
  have a := (cap_upper hk (Nat.le_succ_of_le ht) (sample_within D h)).trans_lt g
  exact ⟨a,a.trans_le (cap_bounds hk ht hb).1⟩

theorem two (ht : 2 ≤ t) (hb : 1 ≤ B)
    (cap : error 2 (t+1) B ≤ 1/(500*t*(t-1:ℝ))) : Witness 2 t B :=
  witness (by decide) ht hb (cap.trans_lt (two_choice ht))

theorem long (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (large : 24245 ≤ t+1 ∨ 23603 ≤ t+1-k)
    (cap : error k (t+1) B ≤ 1/(10000*(t:ℝ))*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k)))) :
    Witness k t B :=
  witness hk ht hb (cap.trans_lt (skew_long hk ht large))

end
end Prophet58.Height
