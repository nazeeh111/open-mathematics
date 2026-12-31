import Row18
import ChannelFive
import Comparison.PriceLevels
import Comparison.Timeline

/-! The exact scope of the formal reduction. Row18 proves the two global
equivalences. Here we count the remaining pairs and state the strict
comparison outside that set. The seed spaces at the two horizons need not agree. -/
namespace Prophet58.Support
open MeasureTheory IID

theorem uncovered : Region.pending.card = 11296390 :=
  Region.size

theorem outside {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T)
    (out : (⟨k,T+1-k⟩ : Σ _j : ℕ, ℕ) ∉ Region.pending) :
    (sInf (Set.range fun L : Law =>
      sSup (seededRewards ν' L (T+1) k) /
        (∫ w, sSup (topKSums w k) ∂draws L (T+1)))) <
    (sInf (Set.range fun L : Law =>
      sSup (seededRewards ν L T k) /
        (∫ w, sSup (topKSums w k) ∂draws L T))) :=
  Region.outside_seeds ν ν' hk ht out

#check Region.weak_problem
#check Region.strict_problem
#print axioms Region.weak_problem
#print axioms Region.strict_problem
#print axioms Region.eighteen
#print axioms many
#print axioms Receipt.gap
#print axioms Share.corner
#print axioms uncovered
#print axioms outside
#print axioms Cruise.strongInterval
#print axioms LongFive.margin
#print axioms Encounter.comparison
#print axioms Encounter.adapt
#print axioms Encounter.affordable
#print axioms Encounter.Barrier.transfer
#print axioms Encounter.curved
#print axioms Encounter.rectangle
#print axioms Encounter.Coverage.comparison
#print axioms Encounter.Bill.unbounded
#print axioms Encounter.Timeline.cover

end Prophet58.Support
