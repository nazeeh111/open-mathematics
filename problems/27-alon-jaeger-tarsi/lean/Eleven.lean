import Pencils
import ElevenWeights

namespace AJTPencil
set_option maxRecDepth 180000
set_option maxHeartbeats 400000000

theorem distance11 :
    bound 11 row11 tri11 [] =
    8402941043890544429344185505710080000000000 := by rfl

theorem distance11Numerator : (8402941043890544429344185505710080000000000 : Int)
    > 4 * 210 * 10^40 := by decide
#print axioms distance11
#print axioms distance11Numerator
end AJTPencil
