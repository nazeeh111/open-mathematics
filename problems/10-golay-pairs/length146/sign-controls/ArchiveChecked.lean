import OddSignArchive
import Masks_3a55016f48331e26a67bdf5b
import Masks_98552c0d69a9f64dd0611082
import Masks_6e0329282b5eea7bbebcde82

namespace SignedArchive146
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def text : String := include_str "archive-input.tsv"
def checked : List (OddSignArchive.Checked 146) := [
  ⟨0x444444444444444445777777777777777777,0x2ffffffffffffffffff,Masks_3a55016f48331e26a67bdf5b.both.2⟩,
  ⟨0xcccccccccccccccccd333333333333333333,0x1555555555555555556555555555555555555,Masks_6e0329282b5eea7bbebcde82.both.1⟩,
  ⟨0x154aa2ad5554aa2ad55552aeab55552aeab55,0x3fe00ffffffffffffffff,Masks_98552c0d69a9f64dd0611082.both.2⟩,
  ⟨0x3fe00ffffffffffffffff,0x154aa2ad5554aa2ad55552aeab55552aeab55,Masks_98552c0d69a9f64dd0611082.both.1⟩,
  ⟨0x2ffffffffffffffffff,0x444444444444444445777777777777777777,Masks_3a55016f48331e26a67bdf5b.both.1⟩,
  ⟨0x1555555555555555556555555555555555555,0xcccccccccccccccccd333333333333333333,Masks_6e0329282b5eea7bbebcde82.both.2⟩
]
private theorem exact_parse : OddSignArchive.parse text = some (checked.map OddSignArchive.pair) := by decide +kernel
theorem excludes_every_archived_row (rows : List (Nat × Nat))
    (hs : OddSignArchive.parse text=some rows) (s t : Nat) (hm : (s,t)∈rows) :
    MajoritySigns.Excluded 146 s t :=
  OddSignArchive.excludes_every_row 146 text checked exact_parse rows hs s t hm
#print axioms excludes_every_archived_row
end SignedArchive146
