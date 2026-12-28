import Direct.SixLoss

/-! The count of positive words after at most three queries.
The last assertion allows either order of the third question. -/

open Finset
namespace Direct.Six
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

theorem fair_count : yesCount ∅ univ = 32 := by decide +kernel

theorem single_counts : ∀ i : Bit,
    yesCount ∅ (univ.erase i) = 11 ∧ yesCount {i} univ = 21 := by decide +kernel

theorem double_counts : ∀ i j : Bit, i ≠ j →
    yesCount ∅ ((univ.erase i).erase j) = 3 ∧
    yesCount (insert i {j}) univ = 13 ∧
    yesCount {i} (univ.erase j) = 8 := by decide +kernel

theorem three_counts : ∀ i j k : Bit, i ≠ j → i ≠ k → j ≠ k →
    let v := yesCount {i} ((univ.erase j).erase k)
    v = 2 ∨ v = 3 := by decide +kernel

end Direct.Six
