import Direct.PilotFront

/-! The charge for a new control reply never exceeds the reference loss. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test

variable {X : Type} {x C K U : X → Bool} {t : Test X} {i : X}

def miss (C K : X → Bool) : Test X → (X → Bool) → ℕ
  | .stop _, _ => 0
  | .ask j b u, x => if K j then miss C K (u (x j)) x
    else if C j = true ∧ x j ≠ b then 1 else 0

theorem unit_miss (C K : X → Bool) (t : Test X) (x : X → Bool) :
    t.miss C K x ≤ 1 := by
  induction t with
  | stop _ => simp [miss]
  | ask j b u ih =>
    rw [miss]
    split
    · exact ih (x j)
    split <;> decide

theorem monotone_paid (more : ∀ j, K j = true → U j = true) :
    t.paid C K x ≤ t.paid C U x := by
  induction t with
  | stop _ => simp [paid]
  | ask j b u ih =>
    cases h : K j with
    | false => simp [paid,h]
    | true =>
      simp only [paid,if_pos h,if_pos (more j h)]
      exact Nat.add_le_add_left (ih (x j)) _

theorem advance (more : ∀ j, K j = true → U j = true)
    (ask : t.query K x = some i) (got : U i = true) :
    t.paid C K x + t.miss C K x ≤ t.paid C U x := by
  induction t with
  | stop _ => simp [query] at ask
  | ask j b u ih =>
    cases h : K j with
    | false =>
      simp [query,h] at ask
      subst j
      simp only [paid,miss,h,Bool.false_eq_true,↓reduceIte,if_pos got,zero_add]
      exact Nat.le_add_right _ _
    | true =>
      rw [query, if_pos h] at ask
      simp only [paid,miss,if_pos h,if_pos (more j h),Nat.add_assoc]
      exact Nat.add_le_add_left (ih (x j) ask) _

end Test

end Direct.Pilot
