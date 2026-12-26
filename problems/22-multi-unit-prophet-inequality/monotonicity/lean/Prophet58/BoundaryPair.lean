import Prophet58.BoundaryRank
import Prophet58.BoundaryLines0
import Prophet58.BoundarySound
import Prophet58.ReachComplete

/-! The cost of a relaxed tree can be too high even using the actual
cutoff and two selections. The statements include the adjacent comparison
on the two separately minimized ratios. -/
namespace Prophet58.Boundary
noncomputable section
open Gate Real

theorem first_margin :
    Nonempty (Calibration 1 30) ∧ 84511/100000 < IID.ratioInf 2 34 ∧
    (∀ C : Calibration 1 30, 17597/100000 < C.p ∧
      2*(1-IID.ratioInf 2 34) - √(64/34)/400 < sSup (attainable 2 30 C.p)) ∧
    1/(400*33)*√(2/(34*32)) < IID.ratioInf 2 33-IID.ratioInf 2 34 := by
  have e := IID.original (by decide : 2 ≤ 34)
  have y := IID.two_scaled (by decide : 2 ≤ 33)
  simp only [Nat.cast_ofNat,show (33:ℝ)+1=34 by norm_num,
    show (34:ℝ)-2=32 by norm_num] at y
  refine ⟨calibration 1 30,by rw [e];exact rate34,?_,y⟩
  intro C
  have h := cap34 C
  refine ⟨by simpa only [show prob 703880 = 17597/100000 by norm_num [prob,D]] using h,?_⟩
  have u := pay (m:=30) (j:=1) (by decide : 703880 ≤ D) h.le C.support.2.le tree2_32 (by decide)
  have r : (136:ℝ)/100 < √(64/34) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [e]
  norm_num [unit,S] at u
  linarith only [u,r,rate34]

theorem first_loss :
    Nonempty (Calibration 1 35) ∧ 84409/100000 < IID.ratioInf 2 39 ∧
    (∀ C : Calibration 1 35, 15845/100000 < C.p ∧
      2*(1-IID.ratioInf 2 39) + 3/10000 < sSup (attainable 2 35 C.p)) ∧
    1/(400*38)*√(2/(39*37)) < IID.ratioInf 2 38-IID.ratioInf 2 39 := by
  have e := IID.original (by decide : 2 ≤ 39)
  have y := IID.two_scaled (by decide : 2 ≤ 38)
  simp only [Nat.cast_ofNat,show (38:ℝ)+1=39 by norm_num,
    show (39:ℝ)-2=37 by norm_num] at y
  refine ⟨calibration 1 35,by rw [e];exact rate39,?_,y⟩
  intro C
  have h := cap39 C
  refine ⟨by simpa only [show prob 633800 = 15845/100000 by norm_num [prob,D]] using h,?_⟩
  have u := pay (m:=35) (j:=1) (by decide : 633800 ≤ D) h.le C.support.2.le tree2_37 (by decide)
  rw [e]
  norm_num [unit,S] at u
  linarith only [u,rate39]

end
end Prophet58.Boundary
