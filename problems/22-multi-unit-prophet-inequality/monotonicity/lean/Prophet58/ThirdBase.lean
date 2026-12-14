import Prophet58.ThirdMoment
import Prophet58.ThirdLog
import Prophet58.SecondDrop

/-! The two small-capacity prices for three rejections. -/

namespace Prophet58.Third
noncomputable section
open Real

theorem test_one :
    stoppedMoment (1/4) (4*log 2) (forcePrice (1/4) (log 6)) 1 3 <
      exp (-(419/1000)-(4*log 2+log 6-419/1000)*(18/100)) := by
  have hs : exp (-((1/4)*(4*log 2))) = 1/2 := by
    rw [show (1/4)*(4*log 2)=log 2 by ring]
    exact Second.quarter (by norm_num)
  have hi : (1/4)+(1-1/4)*exp (-log 6)=3/8 := by
    rw [Second.quarter (by norm_num)]
    norm_num
  have h := form 1 (a := 1/4) (by norm_num) (by norm_num) _ _ _ _ hs hi
  have he : evalMoment (1/4) (1/2) (3/8) 1 = 157/512 := by norm_num [evalMoment]
  let v := 419/1000+(4*log 2+log 6-419/1000)*(18/100)
  have s : exp v < 81/25 :=
    (exp_le_exp.mpr (by unfold v; linarith only [log_two_lt_d9,Second.log_six])).trans_lt
      Second.exp_small
  rw [h,he,show -(419/1000)-(4*log 2+log 6-419/1000)*(18/100) = -v by unfold v;ring,
    exp_neg,← one_div,lt_div_iff₀ (exp_pos _)]
  linarith only [s]

theorem test_two :
    stoppedMoment (2/5) (5/2*log (5/2)) (forcePrice (2/5) (log 5)) 2 3 <
      exp (-(449/1000)-(5/2*log (5/2)+log 5-449/1000/2)*(202/1000)) := by
  have hs : exp (-((2/5)*(5/2*log (5/2)))) = 2/5 := by
    rw [show (2/5)*(5/2*log (5/2))=log (5/2) by ring,Second.quarter (by norm_num)]
    norm_num
  have hi : (2/5)+(1-2/5)*exp (-log 5)=13/25 := by
    rw [Second.quarter (by norm_num)]
    norm_num
  have h := form 2 (a := 2/5) (by norm_num) (by norm_num) _ _ _ _ hs hi
  have he : evalMoment (2/5) (2/5) (13/25) 2 = 23693/78125 := by norm_num [evalMoment]
  let v := 449/1000+(5/2*log (5/2)+log 5-449/1000/2)*(202/1000)
  have s : exp v < 3296/1000 :=
    (exp_le_exp.mpr (by unfold v; linarith only [ln25,ln5])).trans_lt exp_1192
  rw [h,he,show -(449/1000)-(5/2*log (5/2)+log 5-449/1000/2)*(202/1000) = -v by
    unfold v; ring, exp_neg,← one_div,lt_div_iff₀ (exp_pos _)]
  linarith only [s]

theorem loss_one : 18/100 < (↑(0:ℕ)+1:ℝ)*(1-val 1 4) := by
  obtain ⟨C⟩ := calibration 0 1
  have ht := test_one
  apply deficit_test C.allocated C.valid C.fit C.pool (H₀ := 419/1000)
    (s := 4*log 2) (u := log 6)
  · exact (Beta.fourth 0 1).trans (by norm_num [Beta.ceiling])
  · norm_num
  · have d := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<6)).mpr
      (by linarith only [exp_one_lt_d9] : exp 1 < 6)
    norm_num
    linarith only [d,log_pos (show (1:ℝ)<2 by norm_num)]
  · norm_num [rate] at ht ⊢
    exact ht

theorem loss_two : 202/1000 < (↑(1:ℕ)+1:ℝ)*(1-val 2 5) := by
  obtain ⟨C⟩ := calibration 1 1
  have ht := test_two
  apply deficit_test C.allocated C.valid C.fit C.pool (H₀ := 449/1000)
    (s := 5/2*log (5/2)) (u := log 5)
  · exact (Beta.fourth 1 1).trans (by norm_num [Beta.ceiling])
  · norm_num
  · have d := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<5)).mpr
      (by linarith only [exp_one_lt_d9] : exp 1 < 5)
    norm_num
    linarith only [d,log_pos (show (1:ℝ)<5/2 by norm_num)]
  · norm_num [rate] at ht ⊢
    exact ht

end
end Prophet58.Third
