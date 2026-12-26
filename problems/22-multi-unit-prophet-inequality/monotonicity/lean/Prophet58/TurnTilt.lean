import Prophet58.TurnRoot
import Prophet58.TurnData41
import Prophet58.TurnData42

/-! Opposite terminal perturbations bound all calibrated two-slot trees. -/
namespace Prophet58.Turn
noncomputable section
open Band
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

theorem below (C : Calibration 1 37) : late C.t < 4032/100000 := by
  have h := calibrated C checked41 (r := 8437600758/10^10) (by rw [abs_le]; norm_num [bias,real,base])
    (by norm_num) (by norm_num [ceiling,error,tol,real,base])
    (by norm_num [floorPay,error,tol,bias,real,base])
  norm_num [floorPay,error,tol,bias,real,base] at h
  linarith only [h]

theorem above (C : Calibration 1 38) : 4034/100000 < late C.t := by
  have h := calibrated C checked42 (r := 8436017411/10^10) (by rw [abs_le]; norm_num [bias,real,base])
    (by norm_num) (by norm_num [ceiling,error,tol,real,base])
    (by norm_num [floorPay,error,tol,bias,real,base])
  norm_num [floorPay,error,tol,bias,real,base] at h
  linarith only [h]

end
end Prophet58.Turn
