import WeightedResidual
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Tangrams.WeightWords
def word_30 : List Nat := [0, 4, 1, 2, 0, 3, 4, 2, 3, 2, 0, 2, 3, 4, 1, 0, 2, 3, 4, 2]
def stream_30 (j : Nat) : Nat := word_30[j]?.getD 0
private def mass_30 (j : Nat) : Int := ([2, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_30 : ¬ Upper.PairedFactor stream_30 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_30) (D := 2)
  decide +kernel

def word_31 : List Nat := [0, 2, 4, 1, 4, 2, 0, 3, 0, 2, 0, 3, 4, 3, 2, 0, 1, 4, 3, 0]
def stream_31 (j : Nat) : Nat := word_31[j]?.getD 0
private def mass_31 (j : Nat) : Int := ([1, 1, 2, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_31 : ¬ Upper.PairedFactor stream_31 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_31) (D := 2)
  decide +kernel

def word_32 : List Nat := [2, 4, 1, 4, 2, 0, 3, 0, 2, 0, 3, 4, 3, 2, 0, 1, 4, 3]
def stream_32 (j : Nat) : Nat := word_32[j]?.getD 0
private def mass_32 (j : Nat) : Int := ([1, 2, 2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_32 : ¬ Upper.PairedFactor stream_32 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_32) (D := 2)
  decide +kernel

def word_33 : List Nat := [1, 0, 4, 0, 3, 4, 2, 3, 0, 4, 3, 2, 1, 0, 4, 3]
def stream_33 (j : Nat) : Nat := word_33[j]?.getD 0
private def mass_33 (j : Nat) : Int := ([2, 0, 0, 2, 1, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_33 : ¬ Upper.PairedFactor stream_33 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_33) (D := 2)
  decide +kernel

def word_34 : List Nat := [2, 3, 0, 4, 3, 2, 1, 0, 4, 3, 1, 0, 1, 3, 2, 1, 2, 0]
def stream_34 (j : Nat) : Nat := word_34[j]?.getD 0
private def mass_34 (j : Nat) : Int := ([2, 2, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2] : List Int)[j]?.getD 0
theorem reject_34 : ¬ Upper.PairedFactor stream_34 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_34) (D := 2)
  decide +kernel

def word_35 : List Nat := [1, 3, 2, 1, 2, 0, 4, 1, 4, 2, 1, 4, 0, 3, 2, 0, 4, 0]
def stream_35 (j : Nat) : Nat := word_35[j]?.getD 0
private def mass_35 (j : Nat) : Int := ([4, 6, 2, 4, 6, 1, 0, 4, 4, 2, 0, 0, 7, 0, 0, 1, 0, 1] : List Int)[j]?.getD 0
theorem reject_35 : ¬ Upper.PairedFactor stream_35 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_35) (D := 8)
  decide +kernel

def word_36 : List Nat := [3, 2, 1, 2, 0, 4, 1, 4, 2, 1, 4, 0, 3, 2, 0, 4, 0, 1]
def stream_36 (j : Nat) : Nat := word_36[j]?.getD 0
private def mass_36 (j : Nat) : Int := ([2, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 1, 0, 1, 2] : List Int)[j]?.getD 0
theorem reject_36 : ¬ Upper.PairedFactor stream_36 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_36) (D := 2)
  decide +kernel

def word_37 : List Nat := [1, 2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2]
def stream_37 (j : Nat) : Nat := word_37[j]?.getD 0
private def mass_37 (j : Nat) : Int := ([2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_37 : ¬ Upper.PairedFactor stream_37 0 28 := by
  apply WeightedResidual.check_reject (weights := mass_37) (D := 2)
  decide +kernel

def word_38 : List Nat := [2, 3, 4, 0, 2, 1, 0, 2, 4, 2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1]
def stream_38 (j : Nat) : Nat := word_38[j]?.getD 0
private def mass_38 (j : Nat) : Int := ([1, 1, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_38 : ¬ Upper.PairedFactor stream_38 0 28 := by
  apply WeightedResidual.check_reject (weights := mass_38) (D := 2)
  decide +kernel

def word_39 : List Nat := [2, 0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1, 4, 3, 4, 2, 1]
def stream_39 (j : Nat) : Nat := word_39[j]?.getD 0
private def mass_39 (j : Nat) : Int := ([2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 1, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_39 : ¬ Upper.PairedFactor stream_39 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_39) (D := 2)
  decide +kernel

def word_40 : List Nat := [0, 2, 4, 3, 2, 0, 2, 1, 0, 2, 4, 3, 2, 3, 1, 0, 2, 1, 4, 3, 4, 2, 1, 2]
def stream_40 (j : Nat) : Nat := word_40[j]?.getD 0
private def mass_40 (j : Nat) : Int := ([0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 1, 0, 1, 2, 0, 0] : List Int)[j]?.getD 0
theorem reject_40 : ¬ Upper.PairedFactor stream_40 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_40) (D := 2)
  decide +kernel

def word_41 : List Nat := [3, 1, 0, 3, 4, 0, 3, 2, 3, 4, 1, 0, 4, 0, 2, 4]
def stream_41 (j : Nat) : Nat := word_41[j]?.getD 0
private def mass_41 (j : Nat) : Int := ([3, 4, 0, 1, 0, 2, 1, 4, 1, 2, 0, 0, 2, 0, 0, 2] : List Int)[j]?.getD 0
theorem reject_41 : ¬ Upper.PairedFactor stream_41 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_41) (D := 4)
  decide +kernel

def word_42 : List Nat := [0, 1, 3, 4, 1, 0, 3, 2, 1, 4, 0, 3, 4, 0, 1, 0, 3, 4, 0, 2]
def stream_42 (j : Nat) : Nat := word_42[j]?.getD 0
private def mass_42 (j : Nat) : Int := ([1, 1, 2, 0, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_42 : ¬ Upper.PairedFactor stream_42 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_42) (D := 2)
  decide +kernel

def word_43 : List Nat := [4, 0, 3, 4, 0, 1, 0, 3, 4, 0, 2, 1, 3, 4, 3, 0, 2, 0]
def stream_43 (j : Nat) : Nat := word_43[j]?.getD 0
private def mass_43 (j : Nat) : Int := ([2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] : List Int)[j]?.getD 0
theorem reject_43 : ¬ Upper.PairedFactor stream_43 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_43) (D := 2)
  decide +kernel

def word_44 : List Nat := [0, 3, 4, 0, 1, 0, 3, 4, 0, 2, 1, 3, 4, 3, 0, 2, 0, 4]
def stream_44 (j : Nat) : Nat := word_44[j]?.getD 0
private def mass_44 (j : Nat) : Int := ([1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 2] : List Int)[j]?.getD 0
theorem reject_44 : ¬ Upper.PairedFactor stream_44 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_44) (D := 2)
  decide +kernel

def word_45 : List Nat := [0, 4, 3, 0, 1, 0, 2, 4, 0, 4, 3, 4, 1, 3, 0, 2, 1, 0, 1, 3]
def stream_45 (j : Nat) : Nat := word_45[j]?.getD 0
private def mass_45 (j : Nat) : Int := ([1, 1, 0, 2, 1, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_45 : ¬ Upper.PairedFactor stream_45 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_45) (D := 3)
  decide +kernel

def word_46 : List Nat := [3, 2, 1, 4, 0, 3, 4, 3, 1, 4, 0, 3, 2, 3, 0, 1, 4, 1, 3, 0]
def stream_46 (j : Nat) : Nat := word_46[j]?.getD 0
private def mass_46 (j : Nat) : Int := ([0, 2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_46 : ¬ Upper.PairedFactor stream_46 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_46) (D := 2)
  decide +kernel

def word_47 : List Nat := [2, 4, 0, 4, 2, 3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1]
def stream_47 (j : Nat) : Nat := word_47[j]?.getD 0
private def mass_47 (j : Nat) : Int := ([2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 2, 2, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_47 : ¬ Upper.PairedFactor stream_47 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_47) (D := 2)
  decide +kernel

def word_48 : List Nat := [4, 0, 4, 2, 3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2]
def stream_48 (j : Nat) : Nat := word_48[j]?.getD 0
private def mass_48 (j : Nat) : Int := ([1, 0, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_48 : ¬ Upper.PairedFactor stream_48 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_48) (D := 2)
  decide +kernel

def word_49 : List Nat := [3, 4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2, 1, 4, 0, 4, 1, 2]
def stream_49 (j : Nat) : Nat := word_49[j]?.getD 0
private def mass_49 (j : Nat) : Int := ([2, 1, 0, 0, 0, 2, 2, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_49 : ¬ Upper.PairedFactor stream_49 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_49) (D := 2)
  decide +kernel

def word_50 : List Nat := [4, 0, 1, 3, 1, 0, 1, 4, 0, 1, 2, 1, 4, 0, 4, 1, 2, 3]
def stream_50 (j : Nat) : Nat := word_50[j]?.getD 0
private def mass_50 (j : Nat) : Int := ([1, 0, 0, 2, 2, 2, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_50 : ¬ Upper.PairedFactor stream_50 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_50) (D := 2)
  decide +kernel

def word_51 : List Nat := [0, 1, 4, 3, 2, 0, 4, 2, 4, 3, 4, 2, 4, 0, 4, 1, 2, 0]
def stream_51 (j : Nat) : Nat := word_51[j]?.getD 0
private def mass_51 (j : Nat) : Int := ([2, 2, 1, 1, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_51 : ¬ Upper.PairedFactor stream_51 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_51) (D := 2)
  decide +kernel

def word_52 : List Nat := [1, 4, 3, 2, 0, 4, 2, 4, 3, 4, 2, 4, 0, 4, 1, 2]
def stream_52 (j : Nat) : Nat := word_52[j]?.getD 0
private def mass_52 (j : Nat) : Int := ([4, 1, 4, 1, 4, -1, 1, -1, -2, 1, 1, 1, -2, 1, -2, 1] : List Int)[j]?.getD 0
theorem reject_52 : ¬ Upper.PairedFactor stream_52 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_52) (D := 2)
  decide +kernel

def word_53 : List Nat := [2, 0, 2, 4, 3, 2, 1, 0, 3, 0, 2, 0, 3, 1, 4, 2, 4, 3, 2, 4]
def stream_53 (j : Nat) : Nat := word_53[j]?.getD 0
private def mass_53 (j : Nat) : Int := ([4, 2, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 0, 0, 5, 2, 1, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_53 : ¬ Upper.PairedFactor stream_53 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_53) (D := 6)
  decide +kernel

def word_54 : List Nat := [4, 3, 0, 3, 4, 2, 1, 4, 1, 3, 1, 4, 1, 0, 4, 1, 4, 3, 4, 2, 1, 4]
def stream_54 (j : Nat) : Nat := word_54[j]?.getD 0
private def mass_54 (j : Nat) : Int := ([2, 0, 2, 0, 0, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_54 : ¬ Upper.PairedFactor stream_54 0 22 := by
  apply WeightedResidual.check_reject (weights := mass_54) (D := 2)
  decide +kernel

def word_55 : List Nat := [3, 0, 3, 4, 2, 1, 4, 1, 3, 1, 4, 1, 0, 4, 1, 4, 3, 4, 2, 1]
def stream_55 (j : Nat) : Nat := word_55[j]?.getD 0
private def mass_55 (j : Nat) : Int := ([2, 4, 2, 1, 1, 0, 0, 2, 2, 0, 0, 2, 0, 1, 1, 3, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_55 : ¬ Upper.PairedFactor stream_55 0 20 := by
  apply WeightedResidual.check_reject (weights := mass_55) (D := 4)
  decide +kernel

def word_56 : List Nat := [4, 3, 0, 3, 1, 3, 0, 2, 4, 0, 2, 1, 3, 2, 0, 2]
def stream_56 (j : Nat) : Nat := word_56[j]?.getD 0
private def mass_56 (j : Nat) : Int := ([2, 0, 1, 2, 2, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0] : List Int)[j]?.getD 0
theorem reject_56 : ¬ Upper.PairedFactor stream_56 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_56) (D := 2)
  decide +kernel

def word_57 : List Nat := [3, 1, 3, 0, 2, 4, 0, 2, 1, 3, 2, 0, 2, 1, 3, 1, 2, 4, 3, 1, 2, 1, 3, 0]
def stream_57 (j : Nat) : Nat := word_57[j]?.getD 0
private def mass_57 (j : Nat) : Int := ([1, 0, 0, 1, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] : List Int)[j]?.getD 0
theorem reject_57 : ¬ Upper.PairedFactor stream_57 0 24 := by
  apply WeightedResidual.check_reject (weights := mass_57) (D := 2)
  decide +kernel

def word_58 : List Nat := [1, 0, 1, 4, 1, 0, 2, 3, 1, 2, 0, 4, 1, 0, 1, 3]
def stream_58 (j : Nat) : Nat := word_58[j]?.getD 0
private def mass_58 (j : Nat) : Int := ([1, 0, 1, 2, 0, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 0] : List Int)[j]?.getD 0
theorem reject_58 : ¬ Upper.PairedFactor stream_58 0 16 := by
  apply WeightedResidual.check_reject (weights := mass_58) (D := 2)
  decide +kernel

def word_59 : List Nat := [1, 0, 1, 4, 3, 0, 2, 0, 1, 3, 1, 0, 1, 3, 4, 3, 1, 2]
def stream_59 (j : Nat) : Nat := word_59[j]?.getD 0
private def mass_59 (j : Nat) : Int := ([1, 0, 1, 1, 1, 2, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0] : List Int)[j]?.getD 0
theorem reject_59 : ¬ Upper.PairedFactor stream_59 0 18 := by
  apply WeightedResidual.check_reject (weights := mass_59) (D := 2)
  decide +kernel

end Tangrams.WeightWords
