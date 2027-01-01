import Comparison.Assemble
import ClockSixtyFiveProfiles
namespace Prophet58.Encounter.Wait.Integer.ClockSixtyFive
open Prophet58 Prophet58.IID Prophet58.Encounter Prophet58.Encounter.Wait
open Prophet58.Encounter.Wait.Integer Prophet58.Channel Prophet58.Affine MeasureTheory Set
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 6600
set_option Elab.async false

def initial : StartData :=
  ⟨4,38957823757824,27482266571993,3821300501639952365860382⟩

theorem initial_ok : initial.ok spec height r000 = true := by decide +kernel
#print axioms initial_ok
set_option maxHeartbeats 2000000 in
theorem price65 : Dilation.price 6200 65 14 =
    (27464541532819173518227940873247731348196556800000000000000000000000000000 : ℝ) / 7287635555385482727694036379415353821352611433512958412380812500000000000 := by
  have h : Dilation.upper 6200 65 14 * 7287635555385482727694036379415353821352611433512958412380812500000000000 =
      Dilation.lower 6200 65 14 * 27464541532819173518227940873247731348196556800000000000000000000000000000 := by decide +kernel
  have hp : 0 < Dilation.lower 6200 65 14 := by decide +kernel
  rw [Dilation.price,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (↑(Dilation.lower 6200 65 14) : ℝ)]
  exact_mod_cast h
set_option maxHeartbeats 2400000 in
theorem account65 : Account spec 64 6200 8020325 8020326 166903
    50643496448130551799808 14143310853144437723938816 (1/400) := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  all_goals norm_num [spec, Grid.E, money, chargeBound, Integer.rate, lower,
    baseSize, Channel.S, price65]
#print axioms account65
end
end Prophet58.Encounter.Wait.Integer.ClockSixtyFive
