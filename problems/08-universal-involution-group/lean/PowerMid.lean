import PowerPairValues

/-!
Supply the normal-form bits of the commutators as an intermediate
certificate. This separates two kernel computations so their reduction
caches need never coexist.
-/
namespace UniversalInvolutionGroup.PC.Power

namespace Sample
open Lean Batch

elab "midResult%" : term => do
  return expected (commList (binaryCols (lookup (generate 2 10 true))))

end Sample

namespace Batch

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option exponentiation.threshold 512

def midAnswer : Nat → Nat := midResult%
def mid := unaryCols midAnswer

end Batch

end UniversalInvolutionGroup.PC.Power
