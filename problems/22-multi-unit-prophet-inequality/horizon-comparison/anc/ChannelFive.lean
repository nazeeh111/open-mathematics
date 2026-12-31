import Cruise
import Comparison.Range
namespace Prophet58.Support.Cruise
open IID MeasureTheory Real Channel
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

def strictQuote : Quote := ⟨180412,23887,909643,2234895,2234896,202152⟩

theorem strictCheck :
    Route.covers a strictQuote 4 4998 4763 17897486 u0 492649115885 0 = true := by
  decide +kernel

theorem strictPaid {b : ℕ} (lo : 4763 ≤ b+2) (hi : b+2 ≤ 5000) :
    Quote.Paid 0 4 b :=
  Route.interval (ps:=path0) strictCheck finish0 (by norm_num [Channel.S]) lo (by omega)

theorem strictInterval {t : ℕ} (lo : 4767 ≤ t) (hi : t ≤ 5004) :
    seededValue ν' 5 (t+1) < seededValue ν 5 t := by
  rw [seeded_original,seeded_original]
  obtain ⟨b,rfl⟩ : ∃ b, t=4+b+2 := ⟨t-6,by omega⟩
  have p := strictPaid (b:=b) (by omega) (by omega)
  have e := p.point (by norm_num) (by decide) (by omega)
  simp only [zero_mul,div_zero,sub_pos] at e
  exact e
#print axioms strictInterval

def strongQuote : Quote := ⟨180412,21134,909641,2234930,2234931,202153⟩

theorem strongCheck :
    Route.covers a strongQuote 4 4998 4911 17897486 u0 435893403993 2500 = true := by
  decide +kernel

theorem strongPaid {b : ℕ} (lo : 4911 ≤ b+2) (hi : b+2 ≤ 5000) :
    Quote.Paid 400 4 b :=
  Route.interval (ps:=path0) strongCheck finish0 (by norm_num [Channel.S]) lo (by omega)

theorem strongInterval {t : ℕ} (lo : 4915 ≤ t) (hi : t ≤ 5004) :
    1/(400*(t:ℝ)) * √((5:ℝ)/(((t:ℝ)+1)*((t:ℝ)+1-5))) <
      seededValue ν 5 t - seededValue ν' 5 (t+1) := by
  rw [seeded_original,seeded_original]
  obtain ⟨b,rfl⟩ : ∃ b, t=4+b+2 := ⟨t-6,by omega⟩
  have p := strongPaid (b:=b) (by omega) (by omega)
  have e := p.point (by norm_num) (by decide) (by omega)
  push_cast
  rw [show (4:ℝ)+b+2+1=4+b+3 by ring,show (4:ℝ)+b+3-5=b+2 by ring]
  norm_num at e ⊢
  exact e
#print axioms strongInterval
end Prophet58.Support.Cruise
