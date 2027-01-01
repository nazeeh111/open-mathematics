import Comparison.BorrowRange
import Comparison.ClockTest

/-! Test the extrapolation rule on the 6200-pass table. The local
proofs are hypotheses here. Only the two prices use the new horizon. -/
namespace Prophet58.Capacity.Credit
open MeasureTheory IID Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 6800
set_option Elab.async false

def left6100 : EndValue := ⟨7771488,7771489,167359⟩
def right6100 : EndValue := ⟨8080442,8080443,166794⟩

theorem rent :
    Span (64+1) ((g.μ/g.S)*((6200:ℝ)/6100)^g.j) 6100 (money g height extra)
      (1/2000) 61 66 left6100.amount right6100.amount g.j := by
  refine ends (A:=61) (B:=66) (P:=6100) (e:=left6100) (f:=right6100)
    (by decide +kernel) (by decide +kernel) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [g,extra,height,Grid.E,money,unitPrice,EndValue.top,
    EndValue.amount,left6100,right6100,Channel.S]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {start : StartData} {X : List Block} {ls : List Interval} {K T : ℕ}

theorem earlier_test (e : Integer.valid g start height extra X ls = true)
    (a : 61 ≤ K) (b : K ≤ 66) (m : 6100 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (2000*T) <
      value ν K T - value ν' K (T+1) := by
  have h := wide.reuse ν ν' e (Q:=6100) rent (show (61:ℝ) ≤ K by exact_mod_cast a)
    (show (K:ℝ) ≤ 66 by exact_mod_cast b) (by omega) (by norm_num)
    (by decide) (by decide +kernel) (by decide) m
  refine lt_of_eq_of_lt ?_ h
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms rent
#print axioms earlier_test
end
end Prophet58.Capacity.Credit
