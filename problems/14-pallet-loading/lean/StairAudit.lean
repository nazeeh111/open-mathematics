import StairFields
import StairExamples

/-! A direct replay of the five-record verifier and a comparison
on a board where the two rounded tests, physical feasibility and
slicing all give different bounds. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Fifteen Progression

set_option maxHeartbeats 800000 in
theorem replay :
    check 30 26 5 7 9 12 (steps 3 2 1 1)=true ∧
    check 195 93 13 16 26 60 (steps 5 3 2 2)=true ∧
    check 195 93 13 16 50 35 (steps 5 3 1 2)=false ∧
    check 195 93 13 16 26 59 (steps 5 3 2 2)=false ∧
    check 194 93 13 16 26 60 (steps 5 3 2 2)=true ∧
    check 193 93 13 16 26 60 (steps 5 3 2 2)=false := by decide

theorem three_limits (k : ℕ) :
    ((RealTable 195 93 13 16 k 35 ∧ RealTable 195 93 16 13 35 k) ↔ k≤50) ∧
    (RealSplit 195 93 13 16 k 35 ↔ k≤49) ∧
    (Guillotine 195 93 13 16 k 35 ↔ k≤48) := by
  have p : Quota 5 3 1 2 0 :=
    ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide⟩
  exact p.frontiers k

theorem two_regimes :
    ((RealTable 195 93 13 16 50 35 ∧ RealTable 195 93 16 13 35 50) ∧
      ¬RealSplit 195 93 13 16 50 35) ∧
    (RealSplit 195 93 13 16 49 35 ∧ ¬Guillotine 195 93 13 16 49 35) ∧
    Guillotine 195 93 13 16 48 35 ∧
    Minimum 195 93 13 16 26 60 17 := by
  refine ⟨⟨(three_limits _).1.mpr le_rfl,?_⟩,
    ⟨(three_limits _).2.1.mpr le_rfl,?_⟩,(three_limits _).2.2.mpr le_rfl,example_195.1⟩
  · intro impossible
    exact (by decide : ¬50≤49) ((three_limits _).2.1.mp impossible)
  · intro impossible
    exact (by decide : ¬49≤48) ((three_limits _).2.2.mp impossible)

#print axioms replay
#print axioms three_limits
#print axioms two_regimes
end PalletLoading.Support.Sampling.Profile.Runs
