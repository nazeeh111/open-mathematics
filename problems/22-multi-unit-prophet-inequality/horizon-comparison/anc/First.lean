import Comparison.Evidence
import Point

namespace Prophet58.Support.Trial
open IID MeasureTheory Real

theorem first :
    1 / (400*22:ℝ) * √((5:ℝ)/(23*18)) <
      ratioInf 5 22 - ratioInf 5 23 := by
  have e := paid.point (by norm_num) (by decide) (by decide)
  norm_num at e ⊢
  exact e

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω')
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem first_seeded :
    1 / (400*22:ℝ) * √((5:ℝ)/(23*18)) <
      seededValue ν 5 22 - seededValue ν' 5 23 := by
  rw [seeded_original,seeded_original]
  exact first

theorem shorter :
    seededValue ν' 5 23 < seededValue ν 5 22 :=
  sub_pos.mp (lt_trans (by positivity) (first_seeded ν ν'))

#print axioms first_seeded
#print axioms shorter
end Prophet58.Support.Trial

