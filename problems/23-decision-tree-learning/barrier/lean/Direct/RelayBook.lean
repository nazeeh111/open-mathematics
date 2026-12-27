import Direct.RelayFresh

/-! Debiting continuing controls when restarting the horizon. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {P R C : Finset I}
   {h k s t D r : ℕ}

/-- Unfinished controls retained through a reset are billed to both
the offline horizon and the global physical-bit certificate. -/
theorem restart_bound (old : s+h ≤ D) (kept : r ≤ h)
    (life : k = D-r) : r+k = D ∧ s ≤ k := by omega

theorem fresh_step (bound : s+h ≤ D) (move : k+1 = s)
    (next : t ≤ h+1) : k+t ≤ D := by omega

theorem retained_horizon (old : P ⊆ C) (new_bits : R ⊆ C)
    (sep : Disjoint P R) (before : r ≤ P.card) (done : D-r ≤ R.card) :
    D ≤ C.card := by
  have e := card_le_card (union_subset old new_bits)
  rw [card_union_of_disjoint sep] at e
  omega

end Direct.Relay
