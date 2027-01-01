import Comparison.EndValues
import Comparison.Redeem
namespace Prophet58.Capacity.Credit
open Prophet58 Prophet58.IID Prophet58.Encounter Prophet58.Encounter.Wait
open Prophet58.Encounter.Wait.Integer Prophet58.Channel Prophet58.Affine MeasureTheory Set
open Prophet58.Capacity
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 6600
set_option Elab.async false

/-! The following arithmetic checks the price and the allowance.
The local test of the table remains a separate hypothesis. -/

def trial : Channel.Cut := ⟨1,75,18500⟩

theorem tail_ok : trial.ok 65 7498 13 Channel.S 1250000 Channel.S = true := by
  decide +kernel

def g : Grid :=
  ⟨1023,13,65,6200,31680315457678,8998912,2251799813685248,21800,17592186044416⟩
def height : ℤ := 50643496448130551799808
def extra : ℤ := 14143310853144437723938816
def saved : ℝ := (trial.credit:ℝ)/Channel.S

def e63_6200 : EndValue := ⟨7897232,7897233,167127⟩
def e66_6200 : EndValue := ⟨8081139,8081140,166795⟩

theorem near_paid :
    Span (64+1) ((g.μ/g.S)*(1-saved)) 6200 (money g height extra) (1/400)
      63 66 e63_6200.amount e66_6200.amount g.j := by
  refine ends (A:=63) (B:=66) (P:=6200) (e:=e63_6200) (f:=e66_6200)
    (by decide +kernel) (by decide +kernel) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [g,extra,height,Grid.E,money,unitPrice,EndValue.top,
    EndValue.amount,e63_6200,e66_6200,Channel.S,saved,trial]

def e63_7500 : EndValue := ⟨7904126,7904127,167142⟩
def e66_7500 : EndValue := ⟨8088526,8088527,166811⟩

theorem far_paid :
    Span (64+1) ((g.μ/g.S)*(1-0)) 7500 (money g height extra) (1/400)
      63 66 e63_7500.amount e66_7500.amount g.j := by
  refine ends (A:=63) (B:=66) (P:=7500) (e:=e63_7500) (f:=e66_7500)
    (by decide +kernel) (by decide +kernel) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [g,extra,height,Grid.E,money,unitPrice,EndValue.top,
    EndValue.amount,e63_7500,e66_7500,Channel.S,saved,trial]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {k m : ℕ} {start : StartData} {X : List Block} {ls : List Interval}

theorem quantitative (e : Integer.valid g start height extra X ls = true)
    (a : 63 ≤ k+1) (b : k+1 ≤ 66) (pm : 6200 ≤ m+2) :
    size (k+1) (m+2)*(1/400) / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  have grid : Budget g 64 m := by
    refine ⟨Integer.units (by decide +kernel),?_,?_,?_⟩
    · norm_num [g]
    · norm_num [g]
    norm_num [g]
    exact_mod_cast pm
  have lo : 63 ≤ (k:ℝ)+1 := by exact_mod_cast a
  have hi : (k:ℝ)+1 ≤ 66 := by exact_mod_cast b
  by_cases h : m+2 ≤ 7500
  · apply Span.use_credit ν ν' (P:=6200) (θ:=saved) near_paid grid e lo hi
      (by omega) (by decide) pm (by decide) (by norm_num)
      (by norm_num [saved,trial,Channel.S])
    intro w u
    change (trial.credit:ℝ)/Channel.S ≤ Calibration.betaTail (k+13+1) (m+1-13) w.p
    exact Cut_credit tail_ok (by decide) (by omega) (by omega) (by omega)
      (by norm_num [money,height,extra,g,Grid.E])
      (by norm_num [money,height,extra,g,Grid.E,Channel.S]) w u
  apply Span.use_credit ν ν' (P:=7500) (θ:=0) far_paid grid e lo hi
    (by omega) (by decide) (by omega) (by decide) (by norm_num) (by norm_num)
  intro w _
  exact Affine.tail_nonneg ⟨w.support.1.le,w.support.2.le⟩

#print axioms tail_ok
#print axioms near_paid
#print axioms far_paid
#print axioms quantitative
end
end Prophet58.Capacity.Credit
