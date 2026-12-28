import Prophet58.PairComplete

/-! Restate the infimum using direct, adapted acceptance events. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter Topology

def direct (n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n 2) / (∫ w, sSup (topKSums w 2) ∂draws L n))

theorem direct_eq (n : ℕ) : direct n = ratioInf 2 n := by
  simp only [direct, ratioInf, rewards_eq]

theorem direct_drop (T : ℕ) (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < direct T - direct (T+1) := by
  rw [direct_eq, direct_eq]
  exact two_choice h

example {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (T : ℕ) (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < seededValue ν 2 T - seededValue ν 2 (T+1) :=
  two_seeded ν h

example : Tendsto (ratioInf 2) atTop (𝓝 (⨅ i : ℕ, ratioInf 2 (2+i))) :=
  two_limit.2.1

example (T : ℕ) (h : 2 ≤ T) :
    (⨅ i : ℕ, ratioInf 2 (2+i)) + 1/(500*(T-1:ℝ)) < ratioInf 2 T :=
  two_limit.2.2 T h

end
end Prophet58.IID


namespace Prophet58.IID
noncomputable section
open Set MeasureTheory Filter Topology

theorem strict_original (T : ℕ) (h : 2 ≤ T) :
    sInf (range fun L : Law =>
      sSup (decisionRewards L (T+1) 2) / (∫ w, sSup (topKSums w 2) ∂draws L (T+1))) <
    sInf (range fun L : Law =>
      sSup (decisionRewards L T 2) / (∫ w, sSup (topKSums w 2) ∂draws L T)) := by
  change direct (T+1) < direct T
  rw [direct_eq, direct_eq]
  exact two_decreasing h

theorem separate_seeds {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {T : ℕ} (h : 2 ≤ T) :
    1/(500*T*(T-1:ℝ)) < seededValue ν 2 T - seededValue ν' 2 (T+1) := by
  rw [seeded_original, seeded_original]
  exact two_choice h

example : Band.covers 2 252 := Band.checked

example {T : ℕ} (h : 2 ≤ T) :
    requested 2 T < ratioInf 2 T - ratioInf 2 (T+1) := two_requested h

example :
    let b := ⨅ i : ℕ, ratioInf 2 (2+i)
    StrictAnti (fun i : ℕ => ratioInf 2 (2+i)) ∧
    Tendsto (ratioInf 2) atTop (𝓝 b) ∧
    ∀ T : ℕ, 2 ≤ T → b + 1/(500*(T-1:ℝ)) < ratioInf 2 T := two_limit

end
end Prophet58.IID
