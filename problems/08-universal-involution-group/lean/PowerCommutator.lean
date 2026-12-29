import PowerStepAt00
import PowerStepAt06
import PowerStepAt08
import PowerStepAt10
import PowerStepAt12
import PowerStepAt14
import PowerStepAt18
import PowerStepAt26
import PowerStepAt36

/-!
The segments partition the original list of pivots. The resume theorem
uses each checked equality in order and preserves the final word.
-/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

theorem partition : pivots =
    segment0 ++ (segment6 ++ (segment8 ++ (segment10 ++ (segment12 ++ (segment14 ++ (segment18 ++ (segment26 ++ (segment36)))))))) := by
  decide +kernel

end UniversalInvolutionGroup.PC.Power.Batch.Pivot

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

theorem no_marks : ∀ i : Index, i.val < 4 → mid i = 0 := by
  have h : ∀ j : Fin 4, mid ⟨j.val,Nat.lt_trans j.isLt (by decide)⟩ = 0 := by
    decide +kernel
  intro i hi
  exact h ⟨i.val,hi⟩

theorem comm_checked :
    (shortOrder (commList binary) == trim (normal mid letters)) = true := by
  rw [Pivot.init_eq, Pivot.partition,
    Pivot.resume Pivot.interval0,
    Pivot.resume Pivot.interval6,
    Pivot.resume Pivot.interval8,
    Pivot.resume Pivot.interval10,
    Pivot.resume Pivot.interval12,
    Pivot.resume Pivot.interval14,
    Pivot.resume Pivot.interval18,
    Pivot.resume Pivot.interval26]
  exact Pivot.interval36

#print axioms no_marks
#print axioms comm_checked
end UniversalInvolutionGroup.PC.Power.Batch
