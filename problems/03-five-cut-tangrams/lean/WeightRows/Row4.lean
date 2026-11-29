import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_120 : List Nat := [0, 2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3, 1]
def stream_120 (j : Nat) : Nat := word_120[j]?.getD 0
private def mass_120 (j : Nat) : Int := ([1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_120 : ¬ Upper.PairedFactor stream_120 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_120) (D := 2)
  decide +kernel

def word_121 : List Nat := [2, 3, 0, 4, 2, 0, 2, 3, 0, 4, 1, 0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4]
def stream_121 (j : Nat) : Nat := word_121[j]?.getD 0
private def mass_121 (j : Nat) : Int := ([0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_121 : ¬ Upper.PairedFactor stream_121 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_121) (D := 2)
  decide +kernel

def word_122 : List Nat := [1, 0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4]
def stream_122 (j : Nat) : Nat := word_122[j]?.getD 0
private def mass_122 (j : Nat) : Int := ([2, 2, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_122 : ¬ Upper.PairedFactor stream_122 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_122) (D := 2)
  decide +kernel

def word_123 : List Nat := [0, 2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4, 1]
def stream_123 (j : Nat) : Nat := word_123[j]?.getD 0
private def mass_123 (j : Nat) : Int := ([2, 2, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_123 : ¬ Upper.PairedFactor stream_123 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_123) (D := 2)
  decide +kernel

def word_124 : List Nat := [2, 3, 4, 0, 4, 3, 1, 4, 0, 4, 2, 4, 0, 4, 1, 0]
def stream_124 (j : Nat) : Nat := word_124[j]?.getD 0
private def mass_124 (j : Nat) : Int := ([2, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_124 : ¬ Upper.PairedFactor stream_124 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_124) (D := 2)
  decide +kernel

def word_125 : List Nat := [3, 0, 2, 4, 3, 0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2, 3]
def stream_125 (j : Nat) : Nat := word_125[j]?.getD 0
private def mass_125 (j : Nat) : Int := ([1, 1, 2, 4, 0, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 3, 1, 1] : List Int)[j]?.getD 0
theorem reject_125 : ¬ Upper.PairedFactor stream_125 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_125) (D := 4)
  decide +kernel

def word_126 : List Nat := [0, 2, 4, 3, 0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2]
def stream_126 (j : Nat) : Nat := word_126[j]?.getD 0
private def mass_126 (j : Nat) : Int := ([1, 1, 2, 2, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_126 : ¬ Upper.PairedFactor stream_126 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_126) (D := 2)
  decide +kernel

def word_127 : List Nat := [0, 2, 1, 2, 3, 4, 2, 3, 2, 1, 3, 2, 3, 0, 2, 4]
def stream_127 (j : Nat) : Nat := word_127[j]?.getD 0
private def mass_127 (j : Nat) : Int := ([4, 0, 4, 1, 1, 4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_127 : ¬ Upper.PairedFactor stream_127 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_127) (D := 4)
  decide +kernel

def word_128 : List Nat := [0, 2, 4, 0, 2, 0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3]
def stream_128 (j : Nat) : Nat := word_128[j]?.getD 0
private def mass_128 (j : Nat) : Int := ([3, 1, 2, 2, 0, 3, 3, 3, 4, 2, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_128 : ¬ Upper.PairedFactor stream_128 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_128) (D := 6)
  decide +kernel

def word_129 : List Nat := [2, 0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4]
def stream_129 (j : Nat) : Nat := word_129[j]?.getD 0
private def mass_129 (j : Nat) : Int := ([2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_129 : ¬ Upper.PairedFactor stream_129 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_129) (D := 2)
  decide +kernel

def word_130 : List Nat := [0, 1, 0, 4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2]
def stream_130 (j : Nat) : Nat := word_130[j]?.getD 0
private def mass_130 (j : Nat) : Int := ([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_130 : ¬ Upper.PairedFactor stream_130 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_130) (D := 2)
  decide +kernel

def word_131 : List Nat := [4, 3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2, 1]
def stream_131 (j : Nat) : Nat := word_131[j]?.getD 0
private def mass_131 (j : Nat) : Int := ([1, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1] : List Int)[j]?.getD 0
theorem reject_131 : ¬ Upper.PairedFactor stream_131 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_131) (D := 2)
  decide +kernel

def word_132 : List Nat := [3, 2, 4, 1, 4, 0, 2, 4, 1, 0, 1, 4, 3, 2, 4, 2, 1, 4]
def stream_132 (j : Nat) : Nat := word_132[j]?.getD 0
private def mass_132 (j : Nat) : Int := ([2, 0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0] : List Int)[j]?.getD 0
theorem reject_132 : ¬ Upper.PairedFactor stream_132 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_132) (D := 2)
  decide +kernel

def word_133 : List Nat := [0, 2, 0, 4, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 4, 0, 1, 3]
def stream_133 (j : Nat) : Nat := word_133[j]?.getD 0
private def mass_133 (j : Nat) : Int := ([2, 2, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 2, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_133 : ¬ Upper.PairedFactor stream_133 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_133) (D := 2)
  decide +kernel

def word_134 : List Nat := [0, 4, 1, 3, 2, 1, 2, 0, 4, 2, 0, 2, 1, 2, 3, 2, 0, 4, 2, 0, 1, 4, 2, 0]
def stream_134 (j : Nat) : Nat := word_134[j]?.getD 0
private def mass_134 (j : Nat) : Int := ([1, 3, 4, 4, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0] : List Int)[j]?.getD 0
theorem reject_134 : ¬ Upper.PairedFactor stream_134 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_134) (D := 4)
  decide +kernel

def word_135 : List Nat := [4, 1, 3, 2, 1, 2, 0, 4, 2, 0, 2, 1, 2, 3, 2, 0, 4, 2, 0, 1, 4, 2]
def stream_135 (j : Nat) : Nat := word_135[j]?.getD 0
private def mass_135 (j : Nat) : Int := ([6, 3, 5, 1, 3, 1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5] : List Int)[j]?.getD 0
theorem reject_135 : ¬ Upper.PairedFactor stream_135 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_135) (D := 6)
  decide +kernel

def word_136 : List Nat := [3, 0, 3, 4, 1, 2, 0, 2, 3, 1, 0, 2, 3, 0, 2, 4]
def stream_136 (j : Nat) : Nat := word_136[j]?.getD 0
private def mass_136 (j : Nat) : Int := ([1, 1, 1, 2, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_136 : ¬ Upper.PairedFactor stream_136 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_136) (D := 2)
  decide +kernel

def word_137 : List Nat := [2, 4, 3, 2, 4, 1, 0, 4, 1, 2, 3, 2, 1, 0, 1, 4]
def stream_137 (j : Nat) : Nat := word_137[j]?.getD 0
private def mass_137 (j : Nat) : Int := ([0, 1, 2, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 2, 1] : List Int)[j]?.getD 0
theorem reject_137 : ¬ Upper.PairedFactor stream_137 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_137) (D := 2)
  decide +kernel

def word_138 : List Nat := [0, 4, 3, 1, 0, 4, 2, 4, 1, 2, 4, 0, 2, 1, 2, 3, 1, 0]
def stream_138 (j : Nat) : Nat := word_138[j]?.getD 0
private def mass_138 (j : Nat) : Int := ([0, 1, 2, 0, 0, 1, 1, 1, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_138 : ¬ Upper.PairedFactor stream_138 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_138) (D := 2)
  decide +kernel

def word_139 : List Nat := [1, 4, 0, 1, 4, 3, 2, 3, 1, 4, 3, 0, 1, 3, 1, 4, 1, 2]
def stream_139 (j : Nat) : Nat := word_139[j]?.getD 0
private def mass_139 (j : Nat) : Int := ([0, 2, 2, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_139 : ¬ Upper.PairedFactor stream_139 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_139) (D := 2)
  decide +kernel

def word_140 : List Nat := [3, 2, 1, 2, 0, 1, 2, 3, 2, 4, 0, 3, 2, 3, 1, 2, 0, 2, 4, 0, 2, 1]
def stream_140 (j : Nat) : Nat := word_140[j]?.getD 0
private def mass_140 (j : Nat) : Int := ([1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_140 : ¬ Upper.PairedFactor stream_140 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_140) (D := 2)
  decide +kernel

def word_141 : List Nat := [4, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2, 0, 4, 1, 0, 1]
def stream_141 (j : Nat) : Nat := word_141[j]?.getD 0
private def mass_141 (j : Nat) : Int := ([1, 0, 2, 0, 2, 2, 3, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_141 : ¬ Upper.PairedFactor stream_141 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_141) (D := 4)
  decide +kernel

def word_142 : List Nat := [3, 2, 1, 2, 4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0]
def stream_142 (j : Nat) : Nat := word_142[j]?.getD 0
private def mass_142 (j : Nat) : Int := ([2, 2, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_142 : ¬ Upper.PairedFactor stream_142 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_142) (D := 2)
  decide +kernel

def word_143 : List Nat := [2, 4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0, 2, 1, 0, 1, 3, 1, 0]
def stream_143 (j : Nat) : Nat := word_143[j]?.getD 0
private def mass_143 (j : Nat) : Int := ([2, 1, 1, 1, 0, 3, 1, 1, 0, 0, 0, 4, 1, 2, 2, 0, 0, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_143 : ¬ Upper.PairedFactor stream_143 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_143) (D := 4)
  decide +kernel

def word_144 : List Nat := [4, 1, 0, 2, 0, 1, 0, 2, 4, 1, 3, 0, 2, 1, 0, 1, 3, 1, 0, 2]
def stream_144 (j : Nat) : Nat := word_144[j]?.getD 0
private def mass_144 (j : Nat) : Int := ([3, 1, 1, 0, 3, 1, 1, 0, 0, 0, 4, 1, 2, 2, 0, 0, 0, 2, 0, 0] : List Int)[j]?.getD 0
theorem reject_144 : ¬ Upper.PairedFactor stream_144 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_144) (D := 4)
  decide +kernel

def word_145 : List Nat := [0, 1, 2, 0, 4, 2, 1, 3, 1, 2, 4, 2, 0, 1, 0, 3]
def stream_145 (j : Nat) : Nat := word_145[j]?.getD 0
private def mass_145 (j : Nat) : Int := ([2, 1, 2, 2, 4, 0, 3, 4, 1, 0, 0, 0, 0, 1, 2, 0] : List Int)[j]?.getD 0
theorem reject_145 : ¬ Upper.PairedFactor stream_145 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_145) (D := 4)
  decide +kernel

def word_146 : List Nat := [4, 1, 3, 2, 3, 1, 3, 2, 0, 3, 1, 3, 4, 2, 3, 2, 0, 1]
def stream_146 (j : Nat) : Nat := word_146[j]?.getD 0
private def mass_146 (j : Nat) : Int := ([6, 1, 4, 0, 2, 1, 0, 0, 6, 2, 1, 0, 0, 4, 0, 0, 0, 5] : List Int)[j]?.getD 0
theorem reject_146 : ¬ Upper.PairedFactor stream_146 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_146) (D := 6)
  decide +kernel

def word_147 : List Nat := [3, 2, 4, 0, 1, 4, 0, 3, 4, 3, 2, 4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1]
def stream_147 (j : Nat) : Nat := word_147[j]?.getD 0
private def mass_147 (j : Nat) : Int := ([0, 2, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_147 : ¬ Upper.PairedFactor stream_147 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_147) (D := 2)
  decide +kernel

def word_148 : List Nat := [0, 1, 4, 0, 3, 4, 3, 2, 4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1, 3, 2, 4]
def stream_148 (j : Nat) : Nat := word_148[j]?.getD 0
private def mass_148 (j : Nat) : Int := ([3, 3, 1, 2, 3, 2, 2, 3, 0, 2, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_148 : ¬ Upper.PairedFactor stream_148 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_148) (D := 5)
  decide +kernel

def word_149 : List Nat := [4, 0, 4, 1, 4, 3, 4, 1, 0, 4, 1, 3, 2, 4, 3, 2, 3, 1]
def stream_149 (j : Nat) : Nat := word_149[j]?.getD 0
private def mass_149 (j : Nat) : Int := ([3, 4, 0, 0, 1, 2, 1, 3, 0, 0, 0, 2, 2, 1, 0, 0, 2, 1] : List Int)[j]?.getD 0
theorem reject_149 : ¬ Upper.PairedFactor stream_149 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_149) (D := 4)
  decide +kernel

end Tangrams.WeightWords
