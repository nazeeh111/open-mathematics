import ExactCharacterTree
import BinaryWitness
namespace Masks_98552c0d69a9f64dd0611082
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def lags : List Nat := [1, 9, 11, 15, 17, 20, 21, 24, 25, 26, 29, 30, 34, 37, 38, 39, 42, 44, 46, 52, 55, 56, 60, 62, 65, 67, 69, 70]
private theorem checked : GenericPacked.check 146 0x3fe00ffffffffffffffff 0x154aa2ad5554aa2ad55552aeab55552aeab55 lags = true := by decide +kernel
private theorem one : MajoritySigns.Excluded 146 0x3fe00ffffffffffffffff 0x154aa2ad5554aa2ad55552aeab55552aeab55 :=
  GenericPacked.excludes 146 (by decide) _ _ _ checked
theorem both : MajoritySigns.Excluded 146 0x3fe00ffffffffffffffff 0x154aa2ad5554aa2ad55552aeab55552aeab55 ∧
    MajoritySigns.Excluded 146 0x154aa2ad5554aa2ad55552aeab55552aeab55 0x3fe00ffffffffffffffff :=
  ⟨one,MajoritySigns.swap _ _ _ one⟩
#print axioms both
end Masks_98552c0d69a9f64dd0611082
