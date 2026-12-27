import Direct.BudgetWeight
import Direct.BudgetFixing

/-! Restriction decreases volume and weighted rank. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {X : Type} [DecidableEq X]

theorem fix_volume (t : Tree X) (i : X) (b : Bool) :
    (t.fix i b).volume ≤ t.volume := by
  induction t with
  | leaf => exact le_rfl
  | ask j l r x y =>
    rw [Tree.fix,Tree.volume]
    split
    · cases b <;> simp <;> omega
    rw [Tree.volume]
    omega

theorem fix_weight (t : Tree X) (w : X → ℕ) (i : X) (b : Bool) :
    (t.fix i b).weight w ≤ t.weight w := by
  induction t with
  | leaf => exact le_rfl
  | ask j l r x y =>
    rw [Tree.fix,Tree.weight]
    split
    · have := sides (l.weight w) (r.weight w)
      cases b <;> simp <;> omega
    rw [Tree.weight]
    exact Nat.add_le_add_left (combine_mono x y) _

omit [DecidableEq X] in
theorem volume_pos (t : Tree X) : 0 < t.volume := by
  induction t with
  | leaf => exact Nat.zero_lt_succ _
  | ask i l r x y =>
    rw [Tree.volume]
    omega

end Direct.Budget
