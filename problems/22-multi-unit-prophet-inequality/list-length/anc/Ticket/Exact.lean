import Ticket.Grid
import Ticket.Knots

/-! The least ratios at lengths nine and ten are attained and increase.
The horizon and the selection budget are fixed throughout. -/
namespace Prophet58.Ticket.Grid
noncomputable section
open Threshold Height MeasureTheory Set IID
set_option maxHeartbeats 3000000

theorem bound9 : 1934/243 ≤ prophet nine.law 3 2 := by
  have e := prophet_test nine (i:=4) (j:=7) (l:=9) (a:=20/81) (b:=72/81) (c:=150/81)
    rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans ?_ (e ?_)
  · norm_num [Sample.total,nine,values9,Finset.sum_range_succ]
  intro t
  obtain ⟨u,hu,h⟩ := discrete nine t
  change u ≤ 9 at hu
  change freq nine.law t = (u:ℝ)/↑(9:ℕ) at h
  rw [three,h]
  interval_cases u <;> norm_num [layers,min_def]

theorem bound10 : 1817/100 ≤ prophet ten.law 3 2 := by
  have e := prophet_test ten (i:=5) (j:=8) (l:=10) (a:=30/100) (b:=98/100) (c:=171/100)
    rfl (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans ?_ (e ?_)
  · norm_num [Sample.total,ten,values10,Finset.sum_range_succ]
  intro t
  obtain ⟨u,hu,h⟩ := discrete ten t
  change u ≤ 10 at hu
  change freq ten.law t = (u:ℝ)/↑(10:ℕ) at h
  rw [three,h]
  interval_cases u <;> norm_num [layers,min_def]

theorem exact9 : listInf 9 = 1809/1934 := by
  refine exact_value nine rfl ?_ (p:=1229/1934) (q:=1192/3687)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ ?_
  · rw [score_eq (by decide : 2 ≤ 3),div_le_iff₀
      (prophet_pos nine.law (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)),online9]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound9
      (by norm_num : (0:ℝ) ≤ 1809/1934))
    norm_num
  intro u hu
  interval_cases u <;> norm_num [cover,min_def]

theorem exact10 : listInf 10 = 1700/1817 := by
  refine exact_value ten rfl ?_ (p:=1144/1817) (q:=46/143)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ ?_
  · rw [score_eq (by decide : 2 ≤ 3),div_le_iff₀
      (prophet_pos ten.law (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)),online10]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound10
      (by norm_num : (0:ℝ) ≤ 1700/1817))
    norm_num
  intro u hu
  interval_cases u <;> norm_num [cover,min_def]

theorem rise : listInf 10 - listInf 9 = 847/3514078 ∧ listInf 9 < listInf 10 := by
  rw [exact9,exact10]
  norm_num

theorem seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (l : ℕ) :
    sInf (range fun D : {Z : Sample // Z.size=l} =>
      sSup (seededRewards ν D.val.law 3 2) /
        (∫ x, sSup (topKSums x 2) ∂draws D.val.law 3)) = listInf l := by
  simp only [score_seeded,listInf]

end
end Prophet58.Ticket.Grid
