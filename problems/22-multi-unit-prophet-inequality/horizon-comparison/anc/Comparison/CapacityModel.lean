import Comparison.EndValues
import Comparison.Redeem
import Comparison.Assemble
import Comparison.FastParcel
import Comparison.OpenBound

/-! Reindex the two-endpoint test at the actual shorter horizon T.
The two seed spaces can differ, and both infima range over all laws. -/
namespace Prophet58.Capacity
open Affine MeasureTheory IID Set Encounter.Wait Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 6000

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {g : Grid} {r P K T : ℕ} {h z : ℤ} {s A B L U : ℝ}
  {start : StartData} {X : List Block} {ls : List Interval}

def value (ν : Measure Ω) [IsProbabilityMeasure ν] (K T : ℕ) : ℝ :=
  sInf (range fun F : Law => sSup (seededRewards ν F T K) /
    (∫ w, sSup (topKSums w K) ∂draws F T))

theorem to_scale {k m : ℕ}
    (q : size (k+1) (m+2)*s / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3)) :
    s * Real.sqrt (((k+1:ℕ):ℝ) /
      ((((k+m+2:ℕ):ℝ)+1)*(((k+m+2:ℕ):ℝ)+1-((k+1:ℕ):ℝ)))) / ((k+m+2:ℕ):ℝ) <
      value ν (k+1) (k+m+2) - value ν' (k+1) (k+m+2+1) := by
  refine lt_of_eq_of_lt ?_ q
  push_cast
  rw [show (k:ℝ)+m+2+1-((k:ℝ)+1)=m+2 by ring,
    show (k:ℝ)+m+2+1=((k:ℝ)+1)+(m+2) by ring]
  have scale {a b : ℝ} (hk : 0 < a) (hm : 0 < b) :
      size a b = b*Real.sqrt (a/((a+b)*b)) := by
    unfold size
    rw [show a*b/(a+b) = b^2*(a/((a+b)*b)) by field_simp;ring,
      Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hm.le]
  rw [scale (by positivity) (by positivity)]
  field_simp
  ring

theorem Table.model (q : Table g r P h z s A B L U)
    (e : Integer.valid g start h z X ls = true)
    (a : A ≤ (K:ℝ)) (b : (K:ℝ) ≤ B)
    (hk : 5 ≤ K) (pm : P ≤ T+1-K) :
    s * Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / T <
      value ν K T - value ν' K (T+1) := by
  have l := q.low
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, T=k+m+2 := ⟨T-k-2,by omega⟩
  rw [Nat.cast_succ] at a b
  exact to_scale ν ν' (q.gap ν ν' e a b hk (by omega))

theorem Table.ordinary (q : Table g r P h z s A B L U)
    (e : Integer.valid g start h z X ls = true)
    (a : A ≤ (K:ℝ)) (b : (K:ℝ) ≤ B)
    (hk : 5 ≤ K) (pm : P ≤ T+1-K) :
    s * Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / T <
      ratioInf K T - ratioInf K (T+1) := by
  have u := q.model (Measure.dirac ()) (Measure.dirac ()) e a b hk pm
  change _ < seededValue (Measure.dirac ()) K T -
    seededValue (Measure.dirac ()) K (T+1) at u
  rwa [seeded_original,seeded_original] at u

#print axioms Table.model
#print axioms Table.ordinary
end
end Prophet58.Capacity
