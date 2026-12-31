import First
import Middle
import Starter

/-! The first applications in the previous finite window. These
conclusions have no certificate hypotheses. -/
namespace Prophet58.Support.Examples
open Real IID MeasureTheory

variable {k : ℕ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω')
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem small (lo : 5 ≤ k) (hi : k ≤ 6) :
    1 / (400*((k:ℝ)+17)) * √((k:ℝ)/(((k:ℝ)+18)*18)) <
    seededValue ν k (k+17) - seededValue ν' k (k+18) := by
  rw [seeded_original,seeded_original]
  have h := Starter.interval lo hi
  rw [show (k:ℝ)+17+1=(k:ℝ)+18 by ring, show (17:ℝ)+1=18 by norm_num] at h
  exact h

theorem mid (lo : 26 ≤ k) (hi : k ≤ 40) :
    seededValue ν' k (k+18) < seededValue ν k (k+17) := by
  rw [seeded_original,seeded_original]
  have h := Middle.interval lo hi
  rw [zero_mul,div_zero,zero_mul] at h
  exact sub_pos.mp h

theorem both (h : (5 ≤ k ∧ k ≤ 6) ∨ (26 ≤ k ∧ k ≤ 40)) :
    seededValue ν' k (k+18) < seededValue ν k (k+17) := by
  rcases h with h | h
  · exact sub_pos.mp (lt_of_le_of_lt (by positivity) (small ν ν' h.1 h.2))
  exact mid ν ν' h.1 h.2

theorem smaller (h : (5 ≤ k ∧ k ≤ 6) ∨ (26 ≤ k ∧ k ≤ 40)) :
    ratioInf k (k+18) < ratioInf k (k+17) := by
  have t := both (Measure.dirac ()) (Measure.dirac ()) h
  rwa [seeded_original,seeded_original] at t

#print axioms small
#print axioms mid
#print axioms smaller

end Prophet58.Support.Examples
