import Direct.PilotCounter
import Direct.PilotAdvance

/-! Both invariants of a session survive each probe. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test
variable {I X : Type} [DecidableEq I] {x : I → X → Bool}
    {C K U : X → Bool} {A : Finset I} {i : I} {t : Test X} {r : X} {f : I → ℕ}

/-- Advance one simulation and let the others replay the new answer.
Only the selected simulation receives a possible loss. -/
theorem session (cur : ∀ j ∈ A, f j ≤ t.paid C K (x j))
    (ok : balanced A f) (first : ∀ j ∈ A, f i ≤ f j)
    (more : ∀ j, K j = true → U j = true)
    (ask : t.query K (x i) = some r) (got : U r = true) :
    let g := tick f i (t.miss C K (x i))
    balanced A g ∧ ∀ j ∈ A, g j ≤ t.paid C U (x j) := by
  refine ⟨stays ok first (unit_miss ..),?_⟩
  intro j h
  by_cases e : j = i
  · subst j
    simpa only [tick,if_true] using
      (Nat.add_le_add_right (cur i h) (t.miss C K (x i))).trans (advance more ask got)
  simpa [tick,e] using (cur j h).trans (monotone_paid more)
end Test

end Direct.Pilot
