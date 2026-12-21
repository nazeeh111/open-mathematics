import Direct.CompareEmpirical

/-! A finite bound for the output of the dynamic program under two estimation events. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- The explicit fit under the two simultaneous estimation events.
The error and deviation are in unnormalized units. -/
theorem output {k M K h s Z : ℕ} {r threshold : ℚ} (t : DT I)
    (clean : feasible (fun _ => True) ∅ t) (cap : t.leaves ≤ s)
    (mult : ∀ j, uses j t ≤ k+1)
    (mass : I → Pattern I → ℚ) (side : I → Pattern I → I × Bool → ℚ)
    (meas : sampleOK t k r mass) (evt : ∀ j, closeTo t j r (side j))
    (pos : 0 < M) (margin : M + (Fintype.card I*2)*h ≤ K+1)
    (tol : 2*r < (h:ℚ)+1) (trigger : threshold + r ≤ (K:ℚ)+1)
    (m : Input I → ℕ) (fresh : uniformEvent t m s Z) :
    let v := solve (trial k M r threshold mass side) (costs t m) s ∅ s
    v.leaves ≤ s ∧
      2 * (∑ x, m x) * errors ∅ t v + (∑ x, m x) * K ≤ (∑ x, m x) * (s*K) + 4*Z := by
  obtain ⟨u,ok,le,g⟩ := synthesis t clean mult mass side meas evt pos margin tol trigger
  obtain ⟨size,loss⟩ := transfer fresh _ ok (le.trans cap)
  refine ⟨size,?_⟩
  have e := Nat.mul_le_mul_left (∑ x, m x) (g.trans (Nat.mul_le_mul_right K cap))
  rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at e
  rw [Nat.mul_assoc 2]
  omega

end Direct.Compare
