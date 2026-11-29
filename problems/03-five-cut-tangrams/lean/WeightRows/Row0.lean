import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_0 : List Nat := [1, 0, 4, 3, 1, 3, 0, 3, 2, 4, 3, 0, 3, 4, 1, 0, 2, 4, 1, 3]
def stream_0 (j : Nat) : Nat := word_0[j]?.getD 0
private def mass_0 (j : Nat) : Int := ([0, 1, 0, 2, 2, 0, 1, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_0 : ¬ Upper.PairedFactor stream_0 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_0) (D := 2)
  decide +kernel

def word_1 : List Nat := [1, 0, 2, 4, 1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0]
def stream_1 (j : Nat) : Nat := word_1[j]?.getD 0
private def mass_1 (j : Nat) : Int := ([2, 3, 3, 1, 1, 3, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_1 : ¬ Upper.PairedFactor stream_1 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_1) (D := 3)
  decide +kernel

def word_2 : List Nat := [0, 2, 4, 1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0, 1, 4, 1, 0, 2]
def stream_2 (j : Nat) : Nat := word_2[j]?.getD 0
private def mass_2 (j : Nat) : Int := ([1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_2 : ¬ Upper.PairedFactor stream_2 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_2) (D := 2)
  decide +kernel

def word_3 : List Nat := [1, 3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0]
def stream_3 (j : Nat) : Nat := word_3[j]?.getD 0
private def mass_3 (j : Nat) : Int := ([2, 3, 0, 0, 1, 3, 1, 2, 0, 0, 0, 3, 0, 1, 1, 0] : List Int)[j]?.getD 0
theorem reject_3 : ¬ Upper.PairedFactor stream_3 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_3) (D := 3)
  decide +kernel

def word_4 : List Nat := [3, 1, 4, 1, 2, 1, 4, 3, 1, 4, 0, 2, 4, 1, 0, 1]
def stream_4 (j : Nat) : Nat := word_4[j]?.getD 0
private def mass_4 (j : Nat) : Int := ([2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_4 : ¬ Upper.PairedFactor stream_4 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_4) (D := 2)
  decide +kernel

def word_5 : List Nat := [3, 4, 1, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1]
def stream_5 (j : Nat) : Nat := word_5[j]?.getD 0
private def mass_5 (j : Nat) : Int := ([2, 0, 1, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_5 : ¬ Upper.PairedFactor stream_5 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_5) (D := 2)
  decide +kernel

def word_6 : List Nat := [4, 1, 0, 1, 4, 2, 4, 1, 0, 1, 3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1, 3]
def stream_6 (j : Nat) : Nat := word_6[j]?.getD 0
private def mass_6 (j : Nat) : Int := ([0, 1, 0, 0, 2, 2, 0, 1, 0, 0, 2, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_6 : ¬ Upper.PairedFactor stream_6 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_6) (D := 2)
  decide +kernel

def word_7 : List Nat := [3, 0, 2, 1, 4, 1, 2, 1, 0, 2, 1, 3, 1, 0, 4, 1, 0, 2]
def stream_7 (j : Nat) : Nat := word_7[j]?.getD 0
private def mass_7 (j : Nat) : Int := ([7, 3, 0, 2, 7, 0, 4, 1, 0, 2, 0, 0, 5, 1, 0, 0, 1, 3] : List Int)[j]?.getD 0
theorem reject_7 : ¬ Upper.PairedFactor stream_7 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_7) (D := 7)
  decide +kernel

def word_8 : List Nat := [4, 0, 1, 2, 3, 4, 0, 2, 1, 4, 2, 4, 0, 2, 4, 1, 4, 3, 2, 1, 4, 2, 4, 0]
def stream_8 (j : Nat) : Nat := word_8[j]?.getD 0
private def mass_8 (j : Nat) : Int := ([2, 0, 4, 3, 4, 2, 0, 1, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_8 : ¬ Upper.PairedFactor stream_8 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_8) (D := 4)
  decide +kernel

def word_9 : List Nat := [4, 2, 4, 0, 4, 2, 4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2]
def stream_9 (j : Nat) : Nat := word_9[j]?.getD 0
private def mass_9 (j : Nat) : Int := ([1, 1, 0, 4, 2, 0, 0, 4, 0, 3, 0, 4, 0, 1, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_9 : ¬ Upper.PairedFactor stream_9 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_9) (D := 4)
  decide +kernel

def word_10 : List Nat := [2, 4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2, 4, 3, 0, 1, 2, 4, 2, 3, 0, 4, 0, 1, 2]
def stream_10 (j : Nat) : Nat := word_10[j]?.getD 0
private def mass_10 (j : Nat) : Int := ([0, 0, 2, 0, 4, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 4, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_10 : ¬ Upper.PairedFactor stream_10 0 26 := by
  apply WeightedResidual.check_reject (weights := mass_10) (D := 4)
  decide +kernel

def word_11 : List Nat := [4, 3, 0, 2, 4, 1, 2, 4, 2, 3, 1, 2, 4, 3, 0, 1, 2, 4, 2, 3, 0, 4, 0, 1]
def stream_11 (j : Nat) : Nat := word_11[j]?.getD 0
private def mass_11 (j : Nat) : Int := ([1, 1, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] : List Int)[j]?.getD 0
theorem reject_11 : ¬ Upper.PairedFactor stream_11 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_11) (D := 2)
  decide +kernel

def word_12 : List Nat := [4, 1, 2, 4, 3, 4, 2, 4, 0, 4, 2, 4, 1, 4, 2, 3, 2, 4, 0, 4, 3, 4, 2, 3]
def stream_12 (j : Nat) : Nat := word_12[j]?.getD 0
private def mass_12 (j : Nat) : Int := ([3, 8, 3, 1, 2, 1, 1, -1, 8, 1, 1, -3, -4, 1, 1, 2, 1, -1, -4, -1, 2, -1, -1, 2] : List Int)[j]?.getD 0
theorem reject_12 : ¬ Upper.PairedFactor stream_12 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_12) (D := 4)
  decide +kernel

def word_13 : List Nat := [3, 0, 3, 1, 2, 3, 2, 4, 3, 2, 3, 0, 1, 3, 1, 4, 3, 2, 3, 1]
def stream_13 (j : Nat) : Nat := word_13[j]?.getD 0
private def mass_13 (j : Nat) : Int := ([1, 1, 1, 0, 1, 1, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_13 : ¬ Upper.PairedFactor stream_13 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_13) (D := 2)
  decide +kernel

def word_14 : List Nat := [3, 1, 4, 3, 2, 3, 1, 4, 0, 4, 3, 4, 0, 4, 2, 0, 4, 0]
def stream_14 (j : Nat) : Nat := word_14[j]?.getD 0
private def mass_14 (j : Nat) : Int := ([0, 6, 0, 6, 6, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 3, 1, 3] : List Int)[j]?.getD 0
theorem reject_14 : ¬ Upper.PairedFactor stream_14 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_14) (D := 6)
  decide +kernel

def word_15 : List Nat := [2, 3, 1, 4, 0, 4, 3, 4, 0, 4, 2, 0, 4, 0, 1, 4]
def stream_15 (j : Nat) : Nat := word_15[j]?.getD 0
private def mass_15 (j : Nat) : Int := ([6, 6, 6, 0, 2, 0, 0, 2, 0, 2, 0, 3, 1, 3, 0, 0] : List Int)[j]?.getD 0
theorem reject_15 : ¬ Upper.PairedFactor stream_15 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_15) (D := 6)
  decide +kernel

def word_16 : List Nat := [2, 0, 3, 1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3, 2, 3, 1, 0, 1]
def stream_16 (j : Nat) : Nat := word_16[j]?.getD 0
private def mass_16 (j : Nat) : Int := ([2, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_16 : ¬ Upper.PairedFactor stream_16 0 34 := by
  apply WeightedResidual.check_reject (weights := mass_16) (D := 2)
  decide +kernel

def word_17 : List Nat := [0, 3, 1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2]
def stream_17 (j : Nat) : Nat := word_17[j]?.getD 0
private def mass_17 (j : Nat) : Int := ([1, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_17 : ¬ Upper.PairedFactor stream_17 0 34 := by
  apply WeightedResidual.check_reject (weights := mass_17) (D := 2)
  decide +kernel

def word_18 : List Nat := [1, 0, 1, 2, 4, 3, 1, 3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 4, 0, 1, 4, 3, 1, 3]
def stream_18 (j : Nat) : Nat := word_18[j]?.getD 0
private def mass_18 (j : Nat) : Int := ([1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_18 : ¬ Upper.PairedFactor stream_18 0 26 := by
  apply WeightedResidual.check_reject (weights := mass_18) (D := 2)
  decide +kernel

def word_19 : List Nat := [3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3]
def stream_19 (j : Nat) : Nat := word_19[j]?.getD 0
private def mass_19 (j : Nat) : Int := ([3, 0, 0, 1, 1, 2, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_19 : ¬ Upper.PairedFactor stream_19 0 30 := by
  apply WeightedResidual.check_reject (weights := mass_19) (D := 3)
  decide +kernel

def word_20 : List Nat := [2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2]
def stream_20 (j : Nat) : Nat := word_20[j]?.getD 0
private def mass_20 (j : Nat) : Int := ([3, 0, 1, 4, 5, 3, 0, 6, 2, 3, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_20 : ¬ Upper.PairedFactor stream_20 0 28 := by
  apply WeightedResidual.check_reject (weights := mass_20) (D := 6)
  decide +kernel

def word_21 : List Nat := [3, 2, 3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1]
def stream_21 (j : Nat) : Nat := word_21[j]?.getD 0
private def mass_21 (j : Nat) : Int := ([2, 0, 0, 1, 0, 0, 2, 0, 2, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_21 : ¬ Upper.PairedFactor stream_21 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_21) (D := 2)
  decide +kernel

def word_22 : List Nat := [1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3, 1, 2]
def stream_22 (j : Nat) : Nat := word_22[j]?.getD 0
private def mass_22 (j : Nat) : Int := ([2, 0, 0, 1, 3, 4, 1, 3, 2, 0, 0, 0, 2, 0, 0, 0, 2, 1] : List Int)[j]?.getD 0
theorem reject_22 : ¬ Upper.PairedFactor stream_22 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_22) (D := 4)
  decide +kernel

def word_23 : List Nat := [3, 1, 0, 1, 2, 3, 4, 0, 2, 1, 0, 3, 1, 0, 4, 1, 2, 3, 1, 2]
def stream_23 (j : Nat) : Nat := word_23[j]?.getD 0
private def mass_23 (j : Nat) : Int := ([2, 2, 0, 2, 1, 0, 4, 4, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_23 : ¬ Upper.PairedFactor stream_23 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_23) (D := 4)
  decide +kernel

def word_24 : List Nat := [3, 1, 2, 4, 3, 1, 3, 0, 1, 3, 2, 4, 1, 3, 2, 0, 3, 2]
def stream_24 (j : Nat) : Nat := word_24[j]?.getD 0
private def mass_24 (j : Nat) : Int := ([5, 0, 8, 3, 5, 1, 6, 11, 4, 0, 0, 0, 4, 0, 3, 0, 5, 3] : List Int)[j]?.getD 0
theorem reject_24 : ¬ Upper.PairedFactor stream_24 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_24) (D := 11)
  decide +kernel

def word_25 : List Nat := [2, 4, 1, 4, 3, 1, 0, 4, 0, 1, 0, 4, 3, 1, 4, 1, 2, 4, 1, 0]
def stream_25 (j : Nat) : Nat := word_25[j]?.getD 0
private def mass_25 (j : Nat) : Int := ([8, 1, 0, 1, 8, -2, 1, 3, 3, 2, 1, -1, -4, 2, 1, 2, -4, -1, 0, 1] : List Int)[j]?.getD 0
theorem reject_25 : ¬ Upper.PairedFactor stream_25 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_25) (D := 4)
  decide +kernel

def word_26 : List Nat := [4, 0, 1, 0, 4, 3, 1, 4, 1, 2, 4, 1, 0, 4, 0, 3, 2, 4]
def stream_26 (j : Nat) : Nat := word_26[j]?.getD 0
private def mass_26 (j : Nat) : Int := ([1, 1, 1, 1, 0, 2, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_26 : ¬ Upper.PairedFactor stream_26 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_26) (D := 2)
  decide +kernel

def word_27 : List Nat := [4, 1, 4, 2, 3, 0, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 0, 1, 3, 1, 4, 2]
def stream_27 (j : Nat) : Nat := word_27[j]?.getD 0
private def mass_27 (j : Nat) : Int := ([3, 1, 1, 2, 2, 4, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_27 : ¬ Upper.PairedFactor stream_27 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_27) (D := 4)
  decide +kernel

def word_28 : List Nat := [1, 4, 2, 3, 0, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 0, 1, 3, 1, 4, 2, 4]
def stream_28 (j : Nat) : Nat := word_28[j]?.getD 0
private def mass_28 (j : Nat) : Int := ([1, 0, 1, 1, 2, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_28 : ¬ Upper.PairedFactor stream_28 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_28) (D := 2)
  decide +kernel

def word_29 : List Nat := [2, 0, 1, 2, 3, 4, 0, 2, 1, 0, 1, 4, 1, 0, 2, 3]
def stream_29 (j : Nat) : Nat := word_29[j]?.getD 0
private def mass_29 (j : Nat) : Int := ([3, 1, 1, 0, 3, 3, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_29 : ¬ Upper.PairedFactor stream_29 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_29) (D := 3)
  decide +kernel

end Tangrams.WeightWords
