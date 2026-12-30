import RAMBridge
import RAMCut

/-! Complete arithmetic front end. Every arithmetic branch is
charged, even when a smaller test would stop the calculation early. -/

namespace PalletLoading.Waste.RAM

namespace Reg
variable {i j : ℕ}

def transformed (P : R i) (K : N j) :=
  (P.convertBoard K).sort.cut K

theorem transformed_val (P : R i) (K : N j) :
    (P.transformed K).val=(Plan.choose P.val K.val).outcome P.val K.val := by
  simp only [transformed,cut_val,sort_val,change_val,Plan.outcome]

def calculate (P : R i) :=
  let K := P.slack
  let changed := (P.tested K).select (P.transformed K) no
  let full := P.perfectBoard.select yes no
  let positive := (K.eqN (imm 0)).select full changed
  (P.ready K).select positive no

theorem calculate_val (P : R i) : P.calculate.val=Waste.calculate P.val := by
  simp only [calculate,select_eq,ready_eq,eq_eq,imm_val,
    perfect_eq,tested_eq,transformed_val,slack_val,Waste.calculate]
  rfl

end Reg

#print axioms Reg.transformed_val
#print axioms Reg.calculate_val
end PalletLoading.Waste.RAM
