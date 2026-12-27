import Four.Lower
import Four.Upper

/-! Two separate statements about infima. In the five-draw case the
upper bound comes from a *single* distribution. At four draws we need
the lower bound for *every* admissible distribution. -/
namespace Prophet58.FourFive
noncomputable section
open MeasureTheory Set IID

theorem witness :
    sSup (rewards offers 5 2) = 1347689/80000 ∧
    (∫ x, sSup (topKSums x 2) ∂draws offers 5) = 29984143/1600000 := by
  rw [(optimal offers 5 2).csSup_eq,original_prophet offers (by decide : 2 ≤ 5)]
  exact ⟨best,hindsight⟩

theorem bracket :
    sInf (range fun F : Law =>
      sSup (rewards F 5 2) / (∫ w, sSup (topKSums w 2) ∂draws F 5)) ≤
        3850540/4283449 ∧
    (3850540:ℝ)/4283449 < 9/10 ∧ (9:ℝ)/10 < 901/1000 ∧
    901/1000 ≤ sInf (range fun F : Law =>
      sSup (rewards F 4 2) / (∫ w, sSup (topKSums w 2) ∂draws F 4)) :=
  ⟨five,by norm_num,by norm_num,four⟩

theorem margin {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    8847549/4283449000 ≤
      sInf (range fun F : Law =>
        sSup (seededRewards ν F 4 2) / (∫ w, sSup (topKSums w 2) ∂draws F 4)) -
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F 5 2) / (∫ w, sSup (topKSums w 2) ∂draws F 5)) := by
  change 8847549/4283449000 ≤ seededValue ν 2 4 - seededValue ν' 2 5
  rw [seeded_original,seeded_original]
  exact le_trans (by norm_num : (8847549:ℝ)/4283449000 ≤ 901/1000 - 3850540/4283449)
    (sub_le_sub four five)

end
end Prophet58.FourFive

#print axioms Prophet58.FourFive.four_count
#print axioms Prophet58.FourFive.tangent
#print axioms Prophet58.FourFive.layers
#print axioms Prophet58.FourFive.take
#print axioms Prophet58.FourFive.policy
#print axioms Prophet58.FourFive.guarantee
#print axioms Prophet58.FourFive.four
#print axioms Prophet58.FourFive.expectation
#print axioms Prophet58.FourFive.mean_eq
#print axioms Prophet58.FourFive.update
#print axioms Prophet58.FourFive.best
#print axioms Prophet58.FourFive.probability
#print axioms Prophet58.FourFive.width
#print axioms Prophet58.FourFive.hindsight
#print axioms Prophet58.FourFive.five
#print axioms Prophet58.FourFive.witness
#print axioms Prophet58.FourFive.bracket
#print axioms Prophet58.FourFive.margin
