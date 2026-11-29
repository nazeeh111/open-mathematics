import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_90 : List Nat := [1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1, 4, 2]
def stream_90 (j : Nat) : Nat := word_90[j]?.getD 0
private def mass_90 (j : Nat) : Int := ([1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_90 : ¬ Upper.PairedFactor stream_90 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_90) (D := 2)
  decide +kernel

def word_91 : List Nat := [0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 2, 3, 4, 1, 0, 3, 2, 3, 1, 4]
def stream_91 (j : Nat) : Nat := word_91[j]?.getD 0
private def mass_91 (j : Nat) : Int := ([0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_91 : ¬ Upper.PairedFactor stream_91 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_91) (D := 2)
  decide +kernel

def word_92 : List Nat := [1, 4, 1, 0, 4, 1, 3, 2, 0, 3, 4, 3, 2, 4, 1, 3]
def stream_92 (j : Nat) : Nat := word_92[j]?.getD 0
private def mass_92 (j : Nat) : Int := ([2, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_92 : ¬ Upper.PairedFactor stream_92 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_92) (D := 2)
  decide +kernel

def word_93 : List Nat := [4, 1, 0, 4, 1, 3, 2, 0, 3, 4, 3, 2, 4, 1, 3, 1]
def stream_93 (j : Nat) : Nat := word_93[j]?.getD 0
private def mass_93 (j : Nat) : Int := ([1, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_93 : ¬ Upper.PairedFactor stream_93 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_93) (D := 2)
  decide +kernel

def word_94 : List Nat := [4, 2, 3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1]
def stream_94 (j : Nat) : Nat := word_94[j]?.getD 0
private def mass_94 (j : Nat) : Int := ([3, 3, 2, 0, 3, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_94 : ¬ Upper.PairedFactor stream_94 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_94) (D := 3)
  decide +kernel

def word_95 : List Nat := [2, 3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4]
def stream_95 (j : Nat) : Nat := word_95[j]?.getD 0
private def mass_95 (j : Nat) : Int := ([3, 2, 0, 3, 3, 0, 0, 1, 3, 1, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_95 : ¬ Upper.PairedFactor stream_95 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_95) (D := 3)
  decide +kernel

def word_96 : List Nat := [3, 2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4, 1, 2, 1]
def stream_96 (j : Nat) : Nat := word_96[j]?.getD 0
private def mass_96 (j : Nat) : Int := ([5, 3, 3, 6, 0, 0, 1, 6, 1, 3, 1, 0, 0, 0, 0, 3, 0, 0] : List Int)[j]?.getD 0
theorem reject_96 : ¬ Upper.PairedFactor stream_96 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_96) (D := 6)
  decide +kernel

def word_97 : List Nat := [2, 1, 0, 3, 1, 3, 4, 3, 1, 3, 0, 3, 1, 4, 1, 2, 1, 0, 3, 0]
def stream_97 (j : Nat) : Nat := word_97[j]?.getD 0
private def mass_97 (j : Nat) : Int := ([2, 1, 0, 0, 1, 1, 3, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 3] : List Int)[j]?.getD 0
theorem reject_97 : ¬ Upper.PairedFactor stream_97 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_97) (D := 3)
  decide +kernel

def word_98 : List Nat := [3, 1, 3, 0, 3, 1, 4, 1, 2, 1, 0, 3, 0, 1, 4, 1, 3, 0, 3, 2]
def stream_98 (j : Nat) : Nat := word_98[j]?.getD 0
private def mass_98 (j : Nat) : Int := ([2, 1, 1, 0, 0, 0, 3, 0, 3, 2, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_98 : ¬ Upper.PairedFactor stream_98 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_98) (D := 3)
  decide +kernel

def word_99 : List Nat := [4, 2, 3, 1, 2, 3, 0, 4, 0, 3, 0, 4, 1, 0, 4, 3]
def stream_99 (j : Nat) : Nat := word_99[j]?.getD 0
private def mass_99 (j : Nat) : Int := ([2, 2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] : List Int)[j]?.getD 0
theorem reject_99 : ¬ Upper.PairedFactor stream_99 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_99) (D := 2)
  decide +kernel

def word_100 : List Nat := [2, 3, 1, 2, 3, 0, 4, 0, 3, 0, 4, 1, 0, 4, 3, 4]
def stream_100 (j : Nat) : Nat := word_100[j]?.getD 0
private def mass_100 (j : Nat) : Int := ([2, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 2] : List Int)[j]?.getD 0
theorem reject_100 : ¬ Upper.PairedFactor stream_100 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_100) (D := 2)
  decide +kernel

def word_101 : List Nat := [4, 1, 0, 4, 3, 4, 2, 1, 4, 0, 4, 3, 1, 0, 1, 4, 1, 0, 1, 2]
def stream_101 (j : Nat) : Nat := word_101[j]?.getD 0
private def mass_101 (j : Nat) : Int := ([1, 1, 0, 1, 1, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_101 : ¬ Upper.PairedFactor stream_101 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_101) (D := 2)
  decide +kernel

def word_102 : List Nat := [1, 0, 3, 0, 4, 0, 1, 2, 0, 1, 0, 4, 1, 3, 1, 0, 1, 2]
def stream_102 (j : Nat) : Nat := word_102[j]?.getD 0
private def mass_102 (j : Nat) : Int := ([1, 2, 4, 2, 2, 2, 0, 2, 1, 1, 0, 0, 3, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_102 : ¬ Upper.PairedFactor stream_102 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_102) (D := 4)
  decide +kernel

def word_103 : List Nat := [1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2]
def stream_103 (j : Nat) : Nat := word_103[j]?.getD 0
private def mass_103 (j : Nat) : Int := ([3, 4, 4, 2, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_103 : ¬ Upper.PairedFactor stream_103 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_103) (D := 4)
  decide +kernel

def word_104 : List Nat := [1, 4, 3, 2, 0, 3, 4, 0, 1, 3, 0, 3, 2, 4, 3, 1, 4, 3, 0, 1]
def stream_104 (j : Nat) : Nat := word_104[j]?.getD 0
private def mass_104 (j : Nat) : Int := ([3, 0, 0, 3, 1, 1, 3, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_104 : ¬ Upper.PairedFactor stream_104 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_104) (D := 3)
  decide +kernel

def word_105 : List Nat := [2, 4, 3, 1, 4, 3, 0, 1, 3, 4, 2, 0, 1, 0, 3, 4, 3, 0, 1, 3]
def stream_105 (j : Nat) : Nat := word_105[j]?.getD 0
private def mass_105 (j : Nat) : Int := ([2, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_105 : ¬ Upper.PairedFactor stream_105 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_105) (D := 2)
  decide +kernel

def word_106 : List Nat := [1, 3, 0, 2, 3, 0, 3, 4, 3, 1, 0, 2, 1, 3, 1, 0, 4, 3]
def stream_106 (j : Nat) : Nat := word_106[j]?.getD 0
private def mass_106 (j : Nat) : Int := ([1, 0, 0, 2, 0, 2, 2, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_106 : ¬ Upper.PairedFactor stream_106 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_106) (D := 2)
  decide +kernel

def word_107 : List Nat := [3, 1, 2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4]
def stream_107 (j : Nat) : Nat := word_107[j]?.getD 0
private def mass_107 (j : Nat) : Int := ([2, 2, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_107 : ¬ Upper.PairedFactor stream_107 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_107) (D := 2)
  decide +kernel

def word_108 : List Nat := [1, 2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0]
def stream_108 (j : Nat) : Nat := word_108[j]?.getD 0
private def mass_108 (j : Nat) : Int := ([2, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0] : List Int)[j]?.getD 0
theorem reject_108 : ¬ Upper.PairedFactor stream_108 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_108) (D := 2)
  decide +kernel

def word_109 : List Nat := [2, 1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0, 1]
def stream_109 (j : Nat) : Nat := word_109[j]?.getD 0
private def mass_109 (j : Nat) : Int := ([2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] : List Int)[j]?.getD 0
theorem reject_109 : ¬ Upper.PairedFactor stream_109 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_109) (D := 2)
  decide +kernel

def word_110 : List Nat := [1, 3, 0, 4, 3, 4, 1, 4, 3, 4, 2, 3, 4, 1, 3, 0, 4, 0, 3, 0, 1, 2]
def stream_110 (j : Nat) : Nat := word_110[j]?.getD 0
private def mass_110 (j : Nat) : Int := ([1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_110 : ¬ Upper.PairedFactor stream_110 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_110) (D := 2)
  decide +kernel

def word_111 : List Nat := [1, 4, 1, 2, 1, 3, 0, 2, 1, 4, 3, 1, 4, 1, 2, 3, 4, 3, 1, 3, 0, 3, 1, 2]
def stream_111 (j : Nat) : Nat := word_111[j]?.getD 0
private def mass_111 (j : Nat) : Int := ([2, 2, 0, 0, 0, 5, 0, 4, 2, 0, 1, 0, 2, 0, 0, 1, 4, 1, 0, 1, 0, 1, 4, 2] : List Int)[j]?.getD 0
theorem reject_111 : ¬ Upper.PairedFactor stream_111 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_111) (D := 6)
  decide +kernel

def word_112 : List Nat := [0, 2, 4, 0, 3, 4, 2, 4, 1, 4, 2, 3, 0, 4, 0, 2, 4, 1]
def stream_112 (j : Nat) : Nat := word_112[j]?.getD 0
private def mass_112 (j : Nat) : Int := ([0, 1, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_112 : ¬ Upper.PairedFactor stream_112 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_112) (D := 2)
  decide +kernel

def word_113 : List Nat := [4, 2, 3, 0, 4, 0, 2, 4, 1, 4, 0, 1, 3, 2, 4, 2, 3, 1, 3, 2, 4, 2, 0, 1]
def stream_113 (j : Nat) : Nat := word_113[j]?.getD 0
private def mass_113 (j : Nat) : Int := ([1, 1, 0, 2, 1, 0, 1, 1, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_113 : ¬ Upper.PairedFactor stream_113 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_113) (D := 2)
  decide +kernel

def word_114 : List Nat := [1, 4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2]
def stream_114 (j : Nat) : Nat := word_114[j]?.getD 0
private def mass_114 (j : Nat) : Int := ([2, 1, 1, 0, 1, 1, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_114 : ¬ Upper.PairedFactor stream_114 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_114) (D := 2)
  decide +kernel

def word_115 : List Nat := [4, 0, 2, 0, 4, 3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1]
def stream_115 (j : Nat) : Nat := word_115[j]?.getD 0
private def mass_115 (j : Nat) : Int := ([1, 1, 0, 1, 1, 2, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_115 : ¬ Upper.PairedFactor stream_115 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_115) (D := 2)
  decide +kernel

def word_116 : List Nat := [3, 4, 2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4]
def stream_116 (j : Nat) : Nat := word_116[j]?.getD 0
private def mass_116 (j : Nat) : Int := ([2, 0, 1, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_116 : ¬ Upper.PairedFactor stream_116 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_116) (D := 2)
  decide +kernel

def word_117 : List Nat := [2, 1, 4, 0, 3, 4, 3, 2, 0, 3, 4, 0, 3, 0, 1, 3, 4, 3]
def stream_117 (j : Nat) : Nat := word_117[j]?.getD 0
private def mass_117 (j : Nat) : Int := ([4, 4, 3, 1, 0, 1, 3, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_117 : ¬ Upper.PairedFactor stream_117 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_117) (D := 4)
  decide +kernel

def word_118 : List Nat := [3, 1, 0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4]
def stream_118 (j : Nat) : Nat := word_118[j]?.getD 0
private def mass_118 (j : Nat) : Int := ([2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0] : List Int)[j]?.getD 0
theorem reject_118 : ¬ Upper.PairedFactor stream_118 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_118) (D := 2)
  decide +kernel

def word_119 : List Nat := [1, 0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3]
def stream_119 (j : Nat) : Nat := word_119[j]?.getD 0
private def mass_119 (j : Nat) : Int := ([2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2] : List Int)[j]?.getD 0
theorem reject_119 : ¬ Upper.PairedFactor stream_119 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_119) (D := 2)
  decide +kernel

end Tangrams.WeightWords
