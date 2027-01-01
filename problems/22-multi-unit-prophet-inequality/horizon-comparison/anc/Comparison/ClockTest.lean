import Comparison.CapacityModel
import Comparison.Credit

/-! Two consequences of one explicit local test. The grid data,
the cost allowance and all scalar tests are fixed here. The remaining
hypothesis is acceptance of a complete collection of local witnesses. -/
namespace Prophet58.Capacity.Credit
open MeasureTheory IID Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 6600
set_option Elab.async false

def e59 : EndValue := ⟨7644857,7644858,167606⟩
def e68 : EndValue := ⟨8201358,8201359,166587⟩

theorem wide : Capacity.Table g 64 6200 height extra
    (1/14000) 59 68 e59.amount e68.amount := by
  refine ⟨by decide +kernel,by norm_num [g],by norm_num [g],by decide +kernel,
    by decide +kernel,by decide +kernel,by norm_num,?_⟩
  refine ends (A:=59) (B:=68) (P:=6200) (e:=e59) (f:=e68)
    (by decide +kernel) (by decide +kernel) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [g,extra,height,Grid.E,money,unitPrice,EndValue.top,
    EndValue.amount,e59,e68,Channel.S]
#print axioms wide
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {start : StartData} {X : List Block} {ls : List Interval} {K T : ℕ}

theorem range_test (e : Integer.valid g start height extra X ls = true)
    (a : 59 ≤ K) (b : K ≤ 68) (m : 6200 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (14000*T) <
      value ν K T - value ν' K (T+1) := by
  have h := wide.model ν ν' e (show (59:ℝ) ≤ K by exact_mod_cast a)
    (by exact_mod_cast b) (by omega) m
  refine lt_of_eq_of_lt ?_ h
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem stronger_test (e : Integer.valid g start height extra X ls = true)
    (a : 63 ≤ K) (b : K ≤ 66) (h : 6200 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (400*T) <
      value ν K T - value ν' K (T+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, T=k+m+2 := ⟨T-k-2,by omega⟩
  have q := to_scale ν ν' (quantitative ν ν' e a b (m:=m) (by omega))
  refine lt_of_eq_of_lt ?_ q
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms range_test
#print axioms stronger_test
end
end Prophet58.Capacity.Credit
