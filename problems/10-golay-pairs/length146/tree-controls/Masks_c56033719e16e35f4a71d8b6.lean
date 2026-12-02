import ExactCharacterTree
import BinaryWitness
namespace Masks_c56033719e16e35f4a71d8b6
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def xMask : Nat := 0x39d0590
def yMask : Nat := 0x62d590
theorem all_lags : BinaryWitness.allLags 26 xMask yMask=true := by decide +kernel
theorem actual_pair : Golay.binary 26 (Golay.rowA xMask) ∧ Golay.binary 26 (Golay.rowA yMask) ∧ Golay.complementary 26 (Golay.rowA xMask) (Golay.rowA yMask) := BinaryWitness.confirmed 26 xMask yMask all_lags
#print axioms actual_pair
end Masks_c56033719e16e35f4a71d8b6
