import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_150 : List Nat := [1, 2, 4, 1, 2, 1, 3, 0, 1, 4, 2, 0, 1, 0, 2, 0, 1, 3]
def stream_150 (j : Nat) : Nat := word_150[j]?.getD 0
private def mass_150 (j : Nat) : Int := ([1, 0, 2, 1, 0, 1, 1, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_150 : ¬ Upper.PairedFactor stream_150 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_150) (D := 2)
  decide +kernel

def word_151 : List Nat := [2, 4, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2, 4, 0, 1, 2]
def stream_151 (j : Nat) : Nat := word_151[j]?.getD 0
private def mass_151 (j : Nat) : Int := ([0, 1, 1, 1, 1, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_151 : ¬ Upper.PairedFactor stream_151 0 28 := by
  apply WeightedResidual.check_reject (weights := mass_151) (D := 2)
  decide +kernel

def word_152 : List Nat := [4, 1, 3, 0, 3, 4, 2, 1, 4, 2, 3, 0, 2, 1, 3, 0, 3, 1, 4, 0, 2, 3]
def stream_152 (j : Nat) : Nat := word_152[j]?.getD 0
private def mass_152 (j : Nat) : Int := ([9, 6, 2, 0, 0, 1, 6, 4, 1, 2, 8, 0, 0, 0, 2, 0, 0, 4, 1, 10, 0, 0] : List Int)[j]?.getD 0
theorem reject_152 : ¬ Upper.PairedFactor stream_152 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_152) (D := 10)
  decide +kernel

def word_153 : List Nat := [0, 1, 4, 2, 1, 3, 2, 4, 2, 1, 2, 4, 2, 0, 1, 2, 3, 4]
def stream_153 (j : Nat) : Nat := word_153[j]?.getD 0
private def mass_153 (j : Nat) : Int := ([2, 0, 0, 1, 1, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2] : List Int)[j]?.getD 0
theorem reject_153 : ¬ Upper.PairedFactor stream_153 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_153) (D := 2)
  decide +kernel

def word_154 : List Nat := [4, 2, 1, 3, 2, 4, 2, 1, 2, 4, 2, 0, 1, 2, 3, 4, 3, 2, 1, 2, 3, 0]
def stream_154 (j : Nat) : Nat := word_154[j]?.getD 0
private def mass_154 (j : Nat) : Int := ([2, 2, 0, 3, 0, 0, 0, 2, 4, 2, 0, 6, 0, 0, 3, 4, 3, 0, 0, 0, 3, 0] : List Int)[j]?.getD 0
theorem reject_154 : ¬ Upper.PairedFactor stream_154 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_154) (D := 6)
  decide +kernel

def word_155 : List Nat := [2, 1, 3, 0, 3, 1, 3, 2, 3, 1, 3, 0, 4, 0, 3, 1, 3, 0, 2, 1, 3, 2, 1, 4]
def stream_155 (j : Nat) : Nat := word_155[j]?.getD 0
private def mass_155 (j : Nat) : Int := ([1, 1, 0, 3, 0, 0, 0, 3, 4, 0, 0, 0, 4, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_155 : ¬ Upper.PairedFactor stream_155 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_155) (D := 4)
  decide +kernel

def word_156 : List Nat := [4, 1, 2, 3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3]
def stream_156 (j : Nat) : Nat := word_156[j]?.getD 0
private def mass_156 (j : Nat) : Int := ([3, 2, 3, 2, 1, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_156 : ¬ Upper.PairedFactor stream_156 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_156) (D := 3)
  decide +kernel

def word_157 : List Nat := [2, 3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4]
def stream_157 (j : Nat) : Nat := word_157[j]?.getD 0
private def mass_157 (j : Nat) : Int := ([4, 1, 2, 0, 4, 0, 1, 0, 0, 1, 1, -2, 0, 0, 1, -1, 0, 0, 1, -2] : List Int)[j]?.getD 0
theorem reject_157 : ¬ Upper.PairedFactor stream_157 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_157) (D := 2)
  decide +kernel

def word_158 : List Nat := [3, 0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4, 2]
def stream_158 (j : Nat) : Nat := word_158[j]?.getD 0
private def mass_158 (j : Nat) : Int := ([1, 2, 0, 4, 0, 1, 0, 0, 1, 1, 4, 0, 0, 1, -1, 0, 0, 1, -2, -2] : List Int)[j]?.getD 0
theorem reject_158 : ¬ Upper.PairedFactor stream_158 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_158) (D := 2)
  decide +kernel

def word_159 : List Nat := [0, 3, 4, 3, 1, 0, 3, 1, 3, 2, 0, 3, 1, 3, 0, 3, 1, 4, 2, 3]
def stream_159 (j : Nat) : Nat := word_159[j]?.getD 0
private def mass_159 (j : Nat) : Int := ([0, 1, 2, 1, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_159 : ¬ Upper.PairedFactor stream_159 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_159) (D := 2)
  decide +kernel

def word_160 : List Nat := [2, 3, 4, 0, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0]
def stream_160 (j : Nat) : Nat := word_160[j]?.getD 0
private def mass_160 (j : Nat) : Int := ([0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 0] : List Int)[j]?.getD 0
theorem reject_160 : ¬ Upper.PairedFactor stream_160 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_160) (D := 2)
  decide +kernel

def word_161 : List Nat := [1, 3, 2, 0, 4, 1, 2, 1, 3, 4, 2, 4, 0, 4, 2, 1]
def stream_161 (j : Nat) : Nat := word_161[j]?.getD 0
private def mass_161 (j : Nat) : Int := ([0, 2, 1, 1, 1, 2, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_161 : ¬ Upper.PairedFactor stream_161 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_161) (D := 2)
  decide +kernel

def word_162 : List Nat := [4, 2, 1, 2, 4, 2, 3, 1, 0, 4, 2, 4, 1, 3, 2, 4, 2, 1, 0, 4]
def stream_162 (j : Nat) : Nat := word_162[j]?.getD 0
private def mass_162 (j : Nat) : Int := ([1, 1, 0, 1, 0, 0, 2, 0, 2, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_162 : ¬ Upper.PairedFactor stream_162 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_162) (D := 2)
  decide +kernel

def word_163 : List Nat := [2, 1, 2, 4, 2, 3, 1, 0, 4, 2, 4, 1, 3, 2, 4, 2, 1, 0]
def stream_163 (j : Nat) : Nat := word_163[j]?.getD 0
private def mass_163 (j : Nat) : Int := ([2, 2, 2, 1, 0, 4, 2, 2, 3, 0, 1, 2, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_163 : ¬ Upper.PairedFactor stream_163 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_163) (D := 4)
  decide +kernel

def word_164 : List Nat := [0, 4, 1, 0, 3, 1, 2, 0, 4, 0, 3, 0, 4, 0, 2, 4]
def stream_164 (j : Nat) : Nat := word_164[j]?.getD 0
private def mass_164 (j : Nat) : Int := ([1, 0, 2, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_164 : ¬ Upper.PairedFactor stream_164 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_164) (D := 2)
  decide +kernel

def word_165 : List Nat := [1, 3, 1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4]
def stream_165 (j : Nat) : Nat := word_165[j]?.getD 0
private def mass_165 (j : Nat) : Int := ([1, 1, 1, 2, 1, 1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_165 : ¬ Upper.PairedFactor stream_165 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_165) (D := 2)
  decide +kernel

def word_166 : List Nat := [3, 1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1]
def stream_166 (j : Nat) : Nat := word_166[j]?.getD 0
private def mass_166 (j : Nat) : Int := ([1, 1, 2, 1, 1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_166 : ¬ Upper.PairedFactor stream_166 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_166) (D := 2)
  decide +kernel

def word_167 : List Nat := [1, 2, 1, 0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3]
def stream_167 (j : Nat) : Nat := word_167[j]?.getD 0
private def mass_167 (j : Nat) : Int := ([2, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_167 : ¬ Upper.PairedFactor stream_167 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_167) (D := 2)
  decide +kernel

def word_168 : List Nat := [0, 2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3, 2]
def stream_168 (j : Nat) : Nat := word_168[j]?.getD 0
private def mass_168 (j : Nat) : Int := ([4, 2, 1, 0, 2, 0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 0, 0, 0, 0, 6, 1, 4] : List Int)[j]?.getD 0
theorem reject_168 : ¬ Upper.PairedFactor stream_168 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_168) (D := 6)
  decide +kernel

def word_169 : List Nat := [2, 3, 2, 0, 1, 0, 2, 4, 3, 2, 0, 1, 0, 3, 1, 0, 2, 4, 1, 3, 2, 0]
def stream_169 (j : Nat) : Nat := word_169[j]?.getD 0
private def mass_169 (j : Nat) : Int := ([4, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 4, 1, 0, 2] : List Int)[j]?.getD 0
theorem reject_169 : ¬ Upper.PairedFactor stream_169 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_169) (D := 4)
  decide +kernel

def word_170 : List Nat := [4, 1, 3, 2, 0, 1, 4, 0, 1, 3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2]
def stream_170 (j : Nat) : Nat := word_170[j]?.getD 0
private def mass_170 (j : Nat) : Int := ([3, 4, 0, 4, 2, 0, 1, 2, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_170 : ¬ Upper.PairedFactor stream_170 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_170) (D := 4)
  decide +kernel

def word_171 : List Nat := [0, 1, 3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2, 0, 3, 2]
def stream_171 (j : Nat) : Nat := word_171[j]?.getD 0
private def mass_171 (j : Nat) : Int := ([1, 1, 1, 1, 1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 1, 1] : List Int)[j]?.getD 0
theorem reject_171 : ¬ Upper.PairedFactor stream_171 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_171) (D := 2)
  decide +kernel

def word_172 : List Nat := [3, 0, 2, 3, 0, 1, 4, 2, 3, 4, 2, 0, 3, 2, 0, 1]
def stream_172 (j : Nat) : Nat := word_172[j]?.getD 0
private def mass_172 (j : Nat) : Int := ([1, 1, 1, 0, 0, 2, 2, 0, 1, 0, 0, 1, 1, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_172 : ¬ Upper.PairedFactor stream_172 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_172) (D := 2)
  decide +kernel

def word_173 : List Nat := [0, 1, 0, 2, 3, 1, 0, 1, 3, 1, 4, 2, 1, 2, 0, 2, 1, 4]
def stream_173 (j : Nat) : Nat := word_173[j]?.getD 0
private def mass_173 (j : Nat) : Int := ([0, 1, 1, 1, 2, 0, 0, 1, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_173 : ¬ Upper.PairedFactor stream_173 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_173) (D := 2)
  decide +kernel

def word_174 : List Nat := [2, 0, 2, 3, 1, 0, 4, 3, 2, 0, 4, 2, 4, 1, 2, 0, 4, 2]
def stream_174 (j : Nat) : Nat := word_174[j]?.getD 0
private def mass_174 (j : Nat) : Int := ([1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_174 : ¬ Upper.PairedFactor stream_174 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_174) (D := 2)
  decide +kernel

def word_175 : List Nat := [2, 0, 4, 2, 4, 3, 4, 2, 4, 1, 0, 2, 1, 4, 3, 4]
def stream_175 (j : Nat) : Nat := word_175[j]?.getD 0
private def mass_175 (j : Nat) : Int := ([1, 4, 1, 1, -1, 4, -1, 1, 1, 4, -2, 1, -2, 1, -2, 1] : List Int)[j]?.getD 0
theorem reject_175 : ¬ Upper.PairedFactor stream_175 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_175) (D := 2)
  decide +kernel

def word_176 : List Nat := [2, 0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 3, 0, 1]
def stream_176 (j : Nat) : Nat := word_176[j]?.getD 0
private def mass_176 (j : Nat) : Int := ([1, 0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 2, 1, 2, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_176 : ¬ Upper.PairedFactor stream_176 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_176) (D := 2)
  decide +kernel

def word_177 : List Nat := [0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 3, 0, 1, 2]
def stream_177 (j : Nat) : Nat := word_177[j]?.getD 0
private def mass_177 (j : Nat) : Int := ([1, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 1, 1, 2, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_177 : ¬ Upper.PairedFactor stream_177 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_177) (D := 2)
  decide +kernel

def word_178 : List Nat := [2, 0, 1, 3, 4, 3, 2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 3]
def stream_178 (j : Nat) : Nat := word_178[j]?.getD 0
private def mass_178 (j : Nat) : Int := ([1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_178 : ¬ Upper.PairedFactor stream_178 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_178) (D := 2)
  decide +kernel

end Tangrams.WeightWords
