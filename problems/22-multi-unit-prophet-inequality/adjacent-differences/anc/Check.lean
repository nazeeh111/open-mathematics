import Prophet58.DifferencePeak

/-! The two-choice scaled differences at actual infima. The law is
optimized separately at each horizon, with or without a private seed. -/
namespace Prophet58.IID
noncomputable section
open Set MeasureTheory

def fromLaw (n : ℕ) := sInf (range fun L : Law =>
  sSup (rewards L n 2) / (∫ w, sSup (topKSums w 2) ∂draws L n))

def changeAt (n : ℕ) := (n:ℝ)*(n+1)*(fromLaw n-fromLaw (n+1))

theorem direct_turn :
    changeAt 5 < changeAt 6 ∧ changeAt 6 > changeAt 7 ∧
    changeAt 7 > changeAt 8 ∧ changeAt 8 < changeAt 9 :=
  normalized_extrema

theorem direct_high : 276/1000 < changeAt 6 := high6

theorem direct_low : changeAt 8 < 269/1000 := low8

theorem direct_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] :
    let v := fun n => sInf (range fun L : Law =>
      sSup (seededRewards ν L n 2) / (∫ w, sSup (topKSums w 2) ∂draws L n))
    let B := fun (n : ℕ) => (n:ℝ)*(n+1)*(v n-v (n+1))
    B 5 < B 6 ∧ B 6 > B 7 ∧ B 7 > B 8 ∧ B 8 < B 9 :=
  normalized_seed ν
end
end Prophet58.IID

#check Prophet58.IID.fromLaw
#check Prophet58.IID.changeAt
#check Prophet58.IID.direct_turn
#check Prophet58.IID.direct_high
#check Prophet58.IID.direct_low
#check Prophet58.IID.direct_private

#print axioms Prophet58.IID.direct_turn
#print axioms Prophet58.IID.direct_high
#print axioms Prophet58.IID.direct_low
#print axioms Prophet58.IID.direct_private
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.Threshold.Maximizer.sharp
#print axioms Prophet58.Band.upper
#print axioms Prophet58.Band.lower
#print axioms Prophet58.Difference.ratio
#print axioms Prophet58.Difference.at5
#print axioms Prophet58.Difference.at6
#print axioms Prophet58.Difference.at7
#print axioms Prophet58.Difference.at8
#print axioms Prophet58.Difference.at9
#print axioms Prophet58.Difference.at10
#print axioms Prophet58.IID.turn5
#print axioms Prophet58.IID.turn6
#print axioms Prophet58.IID.turn7
#print axioms Prophet58.IID.turn8
#print axioms Prophet58.IID.turn9
#print axioms Prophet58.IID.normalized_extrema
#print axioms Prophet58.IID.high6
#print axioms Prophet58.IID.low8
#print axioms Prophet58.IID.normalized_seed
