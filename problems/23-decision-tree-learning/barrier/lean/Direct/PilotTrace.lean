import Direct.PilotBranch

/-! Reference strategies, their control mistakes and forced questions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

/-- A deterministic reference strategy. A data query may recur when a
light chain is represented by the all-equal word giving its value. -/
inductive Test (X : Type) where
  | stop (b : Bool)
  | ask (i : X) (prediction : Bool) (next : Bool → Test X)

namespace Test

variable {X : Type}

def run : Test X → (X → Bool) → Bool
  | .stop b, _ => b
  | .ask i _ next, x => (next (x i)).run x

def seen [DecidableEq X] : Test X → (X → Bool) → Finset X
  | .stop _, _ => ∅
  | .ask i _ next, x => insert i ((next (x i)).seen x)

def toll (C : X → Bool) : Test X → (X → Bool) → ℕ
  | .stop _, _ => 0
  | .ask i b next, x =>
    (if C i = true ∧ x i ≠ b then 1 else 0) + toll C (next (x i)) x

variable [DecidableEq X] {i : X} {x y : X → Bool} {t : Test X}

theorem agrees (h : ∀ j ∈ t.seen x, x j = y j) : t.run x = t.run y := by
  induction t with
  | stop b => rfl
  | ask j b u ih =>
    rw [seen] at h
    have e := h j (mem_insert_self ..)
    rw [run,run,← e]
    exact ih (x j) (fun k hk => h k (mem_insert_of_mem hk))

theorem forced (h : t.run x ≠ t.run y)
    (only : ∀ j, j ≠ i → x j = y j) : i ∈ t.seen x := by
  by_contra m
  exact h (agrees fun j p => only j (by rintro rfl; exact m p))

end Test

end Direct.Pilot
