import Comparison.Encounter

/-! Transfer a bound on encounters to the two original infima. The two
probability spaces for randomization can be different. -/
namespace Prophet58.Encounter
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 1800000

variable {k m : ℕ} {gain₀ : ℝ} {r : ℝ} {A : Functional}

/-- The split can depend on the law being compared. In particular, the
quantifier on the tree is inside the quantifier on the law. -/
def Affordable (k m : ℕ) (r gain₀ : ℝ) (A : Functional) :=
  ∀ L : Law, ∃ t, Allocated m t A ∧ Fits (k+1) (m+2) t ∧
    total L t (k+1) (m+2) ≤ mean L * (((k:ℝ)+1)*(1-r)-gain₀)

theorem value (pool : Pooled k m r A) (e : Affordable k m r gain₀ A)
    (u : 0 ≤ gain₀) :
    r + gain₀ / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤ val (k+1) (k+m+2) := by
  apply val_lower
  intro L
  obtain ⟨t,a,f,b⟩ := e L
  have h := comparison L a f pool
  rw [(exact_masses a f pool).1] at h
  have g : ((m:ℝ)+2)*r*prophet L (k+m+2) (k+1) + mean L*gain₀ ≤
      ((m:ℝ)+2)*online L (k+m+2) (k+1) := by linarith only [b,h]
  have d := divide_gain (k:=k) (n:=k+m+1) L (by positivity) g
  have y : ((m:ℝ)+2) ≤ ((m:ℝ)+2)*((k:ℝ)+m+2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [show 0 ≤ (k:ℝ)+m by positivity])
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,show (k:ℝ)+m+1+1=k+m+2 by ring,
    min_eq_left (div_le_div_of_nonneg_left u (by positivity) y)] at d
  exact d

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem seeded (C : Calibration k m)
    (e : Affordable k m (val (k+1) (k+m+3)) gain₀ C.J) (u : 0 ≤ gain₀) :
    gain₀ / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  rw [seeded_original,seeded_original,original (by omega),original (by omega)]
  exact le_sub_iff_add_le'.mpr (value C.pool e u)

theorem weak (C : Calibration k m)
    (e : Affordable k m (val (k+1) (k+m+3)) 0 C.J) :
    seededValue ν' (k+1) (k+m+3) ≤ seededValue ν (k+1) (k+m+2) := by
  have a := seeded ν ν' C e le_rfl
  rwa [zero_div,sub_nonneg] at a

theorem strict (C : Calibration k m)
    (e : Affordable k m (val (k+1) (k+m+3)) gain₀ C.J) (u : 0 < gain₀) :
    seededValue ν' (k+1) (k+m+3) < seededValue ν (k+1) (k+m+2) :=
  sub_pos.mp (lt_of_lt_of_le (by positivity) (seeded ν ν' C e u.le))

#print axioms weak
#print axioms strict
#print axioms seeded

end
end Prophet58.Encounter
