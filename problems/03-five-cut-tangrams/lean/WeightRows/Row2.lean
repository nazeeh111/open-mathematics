import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_60 : List Nat := [1, 3, 0, 3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4]
def stream_60 (j : Nat) : Nat := word_60[j]?.getD 0
private def mass_60 (j : Nat) : Int := ([2, 0, 3, 3, 3, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_60 : ¬ Upper.PairedFactor stream_60 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_60) (D := 3)
  decide +kernel

def word_61 : List Nat := [3, 0, 3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4, 1]
def stream_61 (j : Nat) : Nat := word_61[j]?.getD 0
private def mass_61 (j : Nat) : Int := ([1, 4, 1, 4, -1, 1, -1, 4, 1, 1, 1, -2, 1, -2, -2, 1] : List Int)[j]?.getD 0
theorem reject_61 : ¬ Upper.PairedFactor stream_61 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_61) (D := 2)
  decide +kernel

def word_62 : List Nat := [3, 4, 1, 3, 1, 2, 1, 3, 1, 0, 1, 2, 4, 1, 2, 0, 3, 1, 2, 1]
def stream_62 (j : Nat) : Nat := word_62[j]?.getD 0
private def mass_62 (j : Nat) : Int := ([2, 2, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_62 : ¬ Upper.PairedFactor stream_62 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_62) (D := 2)
  decide +kernel

def word_63 : List Nat := [2, 4, 1, 3, 2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0]
def stream_63 (j : Nat) : Nat := word_63[j]?.getD 0
private def mass_63 (j : Nat) : Int := ([2, 0, 1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_63 : ¬ Upper.PairedFactor stream_63 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_63) (D := 2)
  decide +kernel

def word_64 : List Nat := [3, 2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0, 4, 1, 2]
def stream_64 (j : Nat) : Nat := word_64[j]?.getD 0
private def mass_64 (j : Nat) : Int := ([0, 2, 0, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 0, 0, 2, 1, 0, 0, 3, 2, 2] : List Int)[j]?.getD 0
theorem reject_64 : ¬ Upper.PairedFactor stream_64 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_64) (D := 4)
  decide +kernel

def word_65 : List Nat := [2, 1, 2, 4, 2, 0, 1, 3, 4, 2, 3, 2, 1, 3, 2, 4, 2, 0, 4, 1, 2, 3]
def stream_65 (j : Nat) : Nat := word_65[j]?.getD 0
private def mass_65 (j : Nat) : Int := ([2, 0, 2, 1, 0, 0, 2, 2, 3, 0, 2, 2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 2] : List Int)[j]?.getD 0
theorem reject_65 : ¬ Upper.PairedFactor stream_65 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_65) (D := 4)
  decide +kernel

def word_66 : List Nat := [4, 0, 1, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 1, 2]
def stream_66 (j : Nat) : Nat := word_66[j]?.getD 0
private def mass_66 (j : Nat) : Int := ([2, 2, 1, 0, 1, 1, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_66 : ¬ Upper.PairedFactor stream_66 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_66) (D := 2)
  decide +kernel

def word_67 : List Nat := [0, 1, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 1, 2, 4]
def stream_67 (j : Nat) : Nat := word_67[j]?.getD 0
private def mass_67 (j : Nat) : Int := ([2, 1, 2, 1, 1, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_67 : ¬ Upper.PairedFactor stream_67 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_67) (D := 2)
  decide +kernel

def word_68 : List Nat := [4, 0, 4, 3, 4, 2, 4, 3, 4, 0, 1, 3, 4, 3, 1, 2]
def stream_68 (j : Nat) : Nat := word_68[j]?.getD 0
private def mass_68 (j : Nat) : Int := ([2, 2, 2, 0, 0, 4, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_68 : ¬ Upper.PairedFactor stream_68 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_68) (D := 4)
  decide +kernel

def word_69 : List Nat := [4, 0, 2, 1, 0, 3, 1, 0, 4, 1, 2, 3, 1, 2, 1, 0, 2, 1]
def stream_69 (j : Nat) : Nat := word_69[j]?.getD 0
private def mass_69 (j : Nat) : Int := ([2, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_69 : ¬ Upper.PairedFactor stream_69 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_69) (D := 2)
  decide +kernel

def word_70 : List Nat := [1, 2, 4, 0, 1, 3, 1, 4, 1, 0, 2, 4, 0, 1, 0, 4, 0, 3, 1, 0]
def stream_70 (j : Nat) : Nat := word_70[j]?.getD 0
private def mass_70 (j : Nat) : Int := ([2, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_70 : ¬ Upper.PairedFactor stream_70 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_70) (D := 2)
  decide +kernel

def word_71 : List Nat := [2, 4, 0, 1, 3, 1, 4, 1, 0, 2, 4, 0, 1, 0, 4, 0, 3, 1, 0, 1]
def stream_71 (j : Nat) : Nat := word_71[j]?.getD 0
private def mass_71 (j : Nat) : Int := ([3, 1, 0, 2, 6, 0, 5, 4, 0, 0, 0, 0, 0, 2, 1, 4, 0, 0, 2, 2] : List Int)[j]?.getD 0
theorem reject_71 : ¬ Upper.PairedFactor stream_71 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_71) (D := 6)
  decide +kernel

def word_72 : List Nat := [2, 3, 0, 3, 1, 3, 2, 0, 1, 4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4]
def stream_72 (j : Nat) : Nat := word_72[j]?.getD 0
private def mass_72 (j : Nat) : Int := ([1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_72 : ¬ Upper.PairedFactor stream_72 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_72) (D := 2)
  decide +kernel

def word_73 : List Nat := [1, 4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4, 1, 2, 3, 4, 2, 4]
def stream_73 (j : Nat) : Nat := word_73[j]?.getD 0
private def mass_73 (j : Nat) : Int := ([1, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2] : List Int)[j]?.getD 0
theorem reject_73 : ¬ Upper.PairedFactor stream_73 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_73) (D := 2)
  decide +kernel

def word_74 : List Nat := [4, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 1, 4, 1, 2, 3, 4, 2, 4, 1]
def stream_74 (j : Nat) : Nat := word_74[j]?.getD 0
private def mass_74 (j : Nat) : Int := ([1, -1, 4, 0, -1, 4, 0, 1, -2, 0, 1, 2, 1, 0, 1, -2, 1, 1, 1, 0] : List Int)[j]?.getD 0
theorem reject_74 : ¬ Upper.PairedFactor stream_74 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_74) (D := 2)
  decide +kernel

def word_75 : List Nat := [0, 3, 4, 2, 1, 3, 1, 4, 1, 3, 0, 2, 3, 4, 2, 4, 1, 4, 2, 4]
def stream_75 (j : Nat) : Nat := word_75[j]?.getD 0
private def mass_75 (j : Nat) : Int := ([4, 1, 3, 0, 2, 0, 2, 1, 2, 0, 0, 4, 0, 0, 0, 1, 0, 1, 0, 1] : List Int)[j]?.getD 0
theorem reject_75 : ¬ Upper.PairedFactor stream_75 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_75) (D := 4)
  decide +kernel

def word_76 : List Nat := [2, 4, 1, 4, 2, 4, 3, 2, 0, 4, 0, 2, 1, 4, 2, 4, 0, 2, 3, 0]
def stream_76 (j : Nat) : Nat := word_76[j]?.getD 0
private def mass_76 (j : Nat) : Int := ([0, 2, 2, 0, 0, 0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_76 : ¬ Upper.PairedFactor stream_76 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_76) (D := 2)
  decide +kernel

def word_77 : List Nat := [0, 4, 2, 4, 1, 4, 2, 0, 1, 2, 4, 1, 4, 3, 2, 1, 4, 3]
def stream_77 (j : Nat) : Nat := word_77[j]?.getD 0
private def mass_77 (j : Nat) : Int := ([2, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_77 : ¬ Upper.PairedFactor stream_77 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_77) (D := 2)
  decide +kernel

def word_78 : List Nat := [2, 1, 4, 3, 1, 3, 0, 4, 1, 4, 2, 1, 3, 4, 3, 0]
def stream_78 (j : Nat) : Nat := word_78[j]?.getD 0
private def mass_78 (j : Nat) : Int := ([3, 1, 1, 3, 3, 0, 4, 3, 1, 1, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_78 : ¬ Upper.PairedFactor stream_78 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_78) (D := 4)
  decide +kernel

def word_79 : List Nat := [1, 3, 0, 4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3]
def stream_79 (j : Nat) : Nat := word_79[j]?.getD 0
private def mass_79 (j : Nat) : Int := ([1, 0, 2, 1, 1, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_79 : ¬ Upper.PairedFactor stream_79 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_79) (D := 2)
  decide +kernel

def word_80 : List Nat := [0, 4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3, 2, 1, 3, 2]
def stream_80 (j : Nat) : Nat := word_80[j]?.getD 0
private def mass_80 (j : Nat) : Int := ([2, 2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_80 : ¬ Upper.PairedFactor stream_80 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_80) (D := 2)
  decide +kernel

def word_81 : List Nat := [4, 1, 4, 2, 1, 3, 4, 3, 0, 2, 1, 4, 3, 2, 1, 3, 2, 0]
def stream_81 (j : Nat) : Nat := word_81[j]?.getD 0
private def mass_81 (j : Nat) : Int := ([2, 2, 0, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_81 : ¬ Upper.PairedFactor stream_81 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_81) (D := 2)
  decide +kernel

def word_82 : List Nat := [0, 3, 1, 4, 3, 4, 2, 1, 0, 3, 0, 1, 0, 3, 2, 1]
def stream_82 (j : Nat) : Nat := word_82[j]?.getD 0
private def mass_82 (j : Nat) : Int := ([1, 0, 2, 2, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_82 : ¬ Upper.PairedFactor stream_82 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_82) (D := 2)
  decide +kernel

def word_83 : List Nat := [3, 1, 4, 3, 4, 2, 1, 0, 3, 0, 1, 0, 3, 2, 1, 0]
def stream_83 (j : Nat) : Nat := word_83[j]?.getD 0
private def mass_83 (j : Nat) : Int := ([1, 2, 2, 1, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_83 : ¬ Upper.PairedFactor stream_83 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_83) (D := 2)
  decide +kernel

def word_84 : List Nat := [3, 2, 4, 2, 3, 1, 2, 3, 4, 3, 1, 0, 3, 1, 2, 4, 2, 3, 4, 2, 1, 0]
def stream_84 (j : Nat) : Nat := word_84[j]?.getD 0
private def mass_84 (j : Nat) : Int := ([4, 2, 1, 0, 0, 4, 0, 0, 3, 0, 0, 4, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0] : List Int)[j]?.getD 0
theorem reject_84 : ¬ Upper.PairedFactor stream_84 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_84) (D := 4)
  decide +kernel

def word_85 : List Nat := [2, 4, 2, 3, 1, 2, 3, 4, 3, 1, 0, 3, 1, 2, 4, 2, 3, 4, 2, 1, 0, 3]
def stream_85 (j : Nat) : Nat := word_85[j]?.getD 0
private def mass_85 (j : Nat) : Int := ([2, 0, 2, 0, 3, 0, 3, 3, 3, 0, 6, 0, 3, 0, 2, 0, 0, 0, 4, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_85 : ¬ Upper.PairedFactor stream_85 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_85) (D := 6)
  decide +kernel

def word_86 : List Nat := [1, 4, 1, 0, 1, 3, 4, 1, 2, 1, 4, 0, 1, 4, 1, 2, 4, 1, 4, 3]
def stream_86 (j : Nat) : Nat := word_86[j]?.getD 0
private def mass_86 (j : Nat) : Int := ([1, 0, 1, 3, 0, 3, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_86 : ¬ Upper.PairedFactor stream_86 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_86) (D := 3)
  decide +kernel

def word_87 : List Nat := [1, 4, 0, 1, 2, 1, 3, 0, 2, 4, 1, 2, 1, 0, 1, 2, 3, 0]
def stream_87 (j : Nat) : Nat := word_87[j]?.getD 0
private def mass_87 (j : Nat) : Int := ([2, 3, 3, 0, 0, 1, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_87 : ¬ Upper.PairedFactor stream_87 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_87) (D := 3)
  decide +kernel

def word_88 : List Nat := [4, 0, 1, 2, 1, 3, 0, 2, 4, 1, 2, 1, 0, 1, 2, 3, 0, 1]
def stream_88 (j : Nat) : Nat := word_88[j]?.getD 0
private def mass_88 (j : Nat) : Int := ([2, 1, 0, 0, 1, 2, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_88 : ¬ Upper.PairedFactor stream_88 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_88) (D := 2)
  decide +kernel

def word_89 : List Nat := [2, 4, 1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1]
def stream_89 (j : Nat) : Nat := word_89[j]?.getD 0
private def mass_89 (j : Nat) : Int := ([3, 2, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_89 : ¬ Upper.PairedFactor stream_89 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_89) (D := 3)
  decide +kernel

end Tangrams.WeightWords
