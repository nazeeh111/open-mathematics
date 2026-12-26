import Prophet58.BoundaryScale
import Prophet58.BandData00
import Prophet58.BandBound
import Prophet58.AffineMass

/-! Lower bounds for the actual calibrated cutoff at 34 and 39 draws. -/
namespace Prophet58.Boundary
noncomputable section
open Threshold Calibration Affine
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem rate34 : 84511/100000 < val 2 34 := by
  obtain ⟨A⟩ := maximizer 1 31
  have h := (Band.estimates A (Band.checked00 31 (by decide) (by decide))).2.1
  rw [show Band.nominal 31 = 11832650713674798 by decide +kernel] at h
  change 84511/100000 < val (1+1) (1+31+2)
  rw [A.sharp,← one_div,lt_div_iff₀ A.fee_pos]
  norm_num [Band.real,Band.base] at h
  linarith only [h]

theorem mass34 :
    2*(1-84511/100000) < 32*(84511/100000)*betaTail 1 32 (prob 703880) := by
  have e := Affine.Grid.exact_mass 1 32 175970 (by decide)
  have hp : (↑(175970:ℕ):ℝ)/Affine.Grid.P = prob 703880 := by
    norm_num [Affine.Grid.P,prob,D]
  rw [hp] at e
  have test : 30978*Affine.Grid.den 1 32+2704352*Affine.Grid.filled 1 175970 32 <
      2704352*Affine.Grid.den 1 32 := by decide +kernel
  have u : 30978*(Affine.Grid.den 1 32:ℝ)+2704352*Affine.Grid.filled 1 175970 32 <
      2704352*(Affine.Grid.den 1 32:ℝ) := by exact_mod_cast test
  apply lt_of_mul_lt_mul_right _ (Affine.Grid.positive_den 1 32).le
  linarith only [e,u]

theorem cap34 (C : Calibration 1 30) : prob 703880 < C.p := by
  have e := C.tail_identity
  norm_num only [Nat.cast_one,Nat.cast_ofNat,
    show (1:ℝ)+1=2 by norm_num,show (30:ℝ)+2=32 by norm_num] at e
  change 2*(1-val 2 34) = 32*val 2 34*betaTail 1 32 C.p at e
  by_contra! h
  have t := Affine.tail_anti (k:=1) (m:=32) C.support.1.le h (pmax (by decide))
  have a : 0 ≤ betaTail 1 32 C.p :=
    Affine.tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rate34.le
    (by norm_num : (0:ℝ) ≤ 32)) a
  linarith only [e,mass34,g,t,rate34]

theorem rate39 : 84409/100000 < val 2 39 := by
  obtain ⟨A⟩ := maximizer 1 36
  have h := (Band.estimates A (Band.checked00 36 (by decide) (by decide))).2.1
  rw [show Band.nominal 36 = 11846972900691654 by decide +kernel] at h
  change 84409/100000 < val (1+1) (1+36+2)
  rw [A.sharp,← one_div,lt_div_iff₀ A.fee_pos]
  norm_num [Band.real,Band.base] at h
  linarith only [h]

theorem mass39 :
    2*(1-84409/100000) < 37*(84409/100000)*betaTail 1 37 (prob 633800) := by
  have e := Affine.Grid.exact_mass 1 37 158450 (by decide)
  have hp : (↑(158450:ℕ):ℝ)/Affine.Grid.P = prob 633800 := by
    norm_num [Affine.Grid.P,prob,D]
  rw [hp] at e
  have test : 31182*Affine.Grid.den 1 37+3123133*Affine.Grid.filled 1 158450 37 <
      3123133*Affine.Grid.den 1 37 := by decide +kernel
  have u : 31182*(Affine.Grid.den 1 37:ℝ)+3123133*Affine.Grid.filled 1 158450 37 <
      3123133*(Affine.Grid.den 1 37:ℝ) := by exact_mod_cast test
  apply lt_of_mul_lt_mul_right _ (Affine.Grid.positive_den 1 37).le
  linarith only [e,u]

theorem cap39 (C : Calibration 1 35) : prob 633800 < C.p := by
  have e := C.tail_identity
  norm_num only [Nat.cast_one,Nat.cast_ofNat,
    show (1:ℝ)+1=2 by norm_num,show (35:ℝ)+2=37 by norm_num] at e
  change 2*(1-val 2 39) = 37*val 2 39*betaTail 1 37 C.p at e
  by_contra! h
  have t := Affine.tail_anti (k:=1) (m:=37) C.support.1.le h (pmax (by decide))
  have a : 0 ≤ betaTail 1 37 C.p :=
    Affine.tail_nonneg ⟨C.support.1.le,C.support.2.le⟩
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rate39.le
    (by norm_num : (0:ℝ) ≤ 37)) a
  linarith only [e,mass39,g,t,rate39]

end
end Prophet58.Boundary
