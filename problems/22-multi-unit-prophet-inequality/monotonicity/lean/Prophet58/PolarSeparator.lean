import Prophet58.BandData06
import Prophet58.BandBound
import Prophet58.AffineMass

/-! At 160 observations the lower bound on the original infimum puts
the actual separator strictly above 1/20. -/
namespace Prophet58.Polar
noncomputable section
open Threshold Calibration Affine

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem lower160 : 419/500 < val 2 160 := by
  obtain ⟨A⟩ := maximizer 1 157
  have h := (Band.estimates A (Band.checked06 157 (by decide) (by decide))).2.1
  rw [show Band.nominal 157 = 11921210716539060 by decide +kernel] at h
  change 419/500 < val (1+1) (1+157+2)
  rw [A.sharp,← one_div,
    lt_div_iff₀ A.fee_pos]
  norm_num [Band.real,Band.base] at h
  linarith only [h]

theorem tail158 :
    1/3 < 158 * (5/6) * betaTail 1 158 (1/20) := by
  have e := Affine.Grid.exact_mass 1 158 50000 (by decide)
  have hp : (↑(50000:ℕ):ℝ)/Affine.Grid.P = 1/20 := by norm_num [Affine.Grid.P]
  rw [hp] at e
  have test : 2 * Affine.Grid.den 1 158 + 790 * Affine.Grid.filled 1 50000 158 <
      790 * Affine.Grid.den 1 158 := by decide +kernel
  have u : 2 * (Affine.Grid.den 1 158:ℝ) + 790 * Affine.Grid.filled 1 50000 158 <
      790 * (Affine.Grid.den 1 158:ℝ) := by exact_mod_cast test
  apply lt_of_mul_lt_mul_right _ (Affine.Grid.positive_den 1 158).le
  linarith only [e,u]

theorem separator160 (C : Calibration 1 156) : 1/20 < C.p := by
  have e := C.tail_identity
  norm_num only [Nat.cast_one,Nat.cast_ofNat,
    show (1:ℝ)+1=2 by norm_num,show (156:ℝ)+2=158 by norm_num] at e
  change 2*(1-val 2 160) = 158*val 2 160 * betaTail 1 158 C.p at e
  by_contra! h
  have t := Affine.tail_anti (k:=1) (m:=158) C.support.1.le h (by norm_num)
  have v : 5/6 ≤ val 2 160 := by linarith only [lower160]
  have a : 0 ≤ betaTail 1 158 C.p :=
    Affine.tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by norm_num : (0:ℝ) ≤ 158)) a
  linarith only [e,tail158,g,t,v]

end
end Prophet58.Polar
