import Prophet58.TurnComplete

/-! A separate application of the terminal-event test and its connection
to the original two-choice infimum. -/
namespace Prophet58.Turn
noncomputable section
open Rank IID MeasureTheory

theorem direct_law : ratioInf 2 42 < ratioInf 2 41 :=
  comparison.1

theorem direct_seed {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] : seededValue ν 2 42 < seededValue ν 2 41 := by
  rw [seeded_original,seeded_original]
  exact direct_law

theorem direct_short (S : Calibration 1 37) :
    avg S.t (waits 39) < 4032/100000 := by
  rw [← late_avg S.fit]
  exact below S

theorem direct_long (L : Calibration 1 38) :
    4034/100000 < avg L.t (waits 40) := by
  rw [← late_avg L.fit]
  exact above L

theorem direct_gap (L : Calibration 1 38) (S : Calibration 1 37)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Fin n → Bits)
    (r : Fin n → ℕ) (hr : ∀ i, r i < 40)
    (h : ∑ i, p i * waits 40 (w i) = avg L.t (waits 40)) :
    avg S.t (waits 39) + 1/50000 <
      ∑ i, p i * waits 39 (Rank.erase (r i) 40 (w i)) :=
  obstruction L S p hp w r hr h

theorem direct_existence :
    Nonempty (Calibration 1 38) ∧ Nonempty (Calibration 1 37) ∧
    ∀ L S, ¬ Realizes L S :=
  comparison.2

end
end Prophet58.Turn

#print axioms Prophet58.Turn.direct_law
#print axioms Prophet58.Turn.direct_seed
#print axioms Prophet58.Turn.direct_short
#print axioms Prophet58.Turn.direct_long
#print axioms Prophet58.Turn.direct_gap
#print axioms Prophet58.Turn.direct_existence
#print axioms Prophet58.Turn.close_real
#print axioms Prophet58.Turn.path_induction
#print axioms Prophet58.Turn.tight_mul
#print axioms Prophet58.Turn.tol_zero
#print axioms Prophet58.Turn.tol_next
#print axioms Prophet58.Turn.tight_pair
#print axioms Prophet58.Turn.upper_pair
#print axioms Prophet58.Turn.payment_upper
#print axioms Prophet58.Turn.lower_pair
#print axioms Prophet58.Turn.payment_lower
#print axioms Prophet58.Turn.minor_cont
#print axioms Prophet58.Turn.minor_end
#print axioms Prophet58.Turn.minor_line
#print axioms Prophet58.Turn.minor_hit
#print axioms Prophet58.Turn.wide
#print axioms Prophet58.Turn.allowance
#print axioms Prophet58.Turn.minor_avg
#print axioms Prophet58.Turn.slot
#print axioms Prophet58.Turn.empty
#print axioms Prophet58.Turn.leaf
#print axioms Prophet58.Turn.step
#print axioms Prophet58.Turn.table
#print axioms Prophet58.Turn.control
#print axioms Prophet58.Turn.calibrated
#print axioms Prophet58.Turn.checked41
#print axioms Prophet58.Turn.checked42
#print axioms Prophet58.Turn.between
#print axioms Prophet58.Turn.persists
#print axioms Prophet58.Turn.small
#print axioms Prophet58.Turn.late_avg
#print axioms Prophet58.Turn.monotone
#print axioms Prophet58.Turn.below
#print axioms Prophet58.Turn.above
#print axioms Prophet58.Turn.obstruction
#print axioms Prophet58.Turn.comparison
