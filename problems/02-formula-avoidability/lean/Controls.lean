import Blocks
import BinaryCuts

/-!
Sanity checks of two failure paths, independent of the main proof.
The two tests use the actual binary tape and the actual unguarded
source square instance.
-/

open FormulaAvoidability.B5 FormulaAvoidability.B5.Marked

set_option maxRecDepth 40000
set_option maxHeartbeats 0

/- The binary word begins with 0000. An invented cut at the second
   zero would require a marked block start where there is none. -/
example : (binaryBoard.mark.testBit 0, binaryBoard.mark.testBit 1,
    binaryBoard.mark.testBit 4) = (true,false,true) := by decide +kernel

/- Emptying the family forces rejection at a surviving branch.
   This exercises decoding and the successor test. -/
example : viable sourceMachine squareGoal (order 0)
    (replyCheck SourceReplies.chart sourceMachine
      (follow {Data.catalog with size := 0})) = false := by
  decide +kernel

/- A single literal at the base stage cannot be dismissed by an
   empty test family. -/
example : shortBase ⟨[[Sum.inr 0]], fun _ => blankGuard⟩ = false := by decide

