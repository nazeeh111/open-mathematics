import Direct.PilotBranch

/-! A failed data pin after successful control tests settles the answer. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

/- After the control pins hold, the remaining enabling condition
is either vacuous or a product of required data signs. -/
variable {I : Type}

theorem on_pin (f : Bool → (I → Bool) → Bool) (y : I)
    (m : ∀ b, Monotone (f b)) (b : Bool)
    (hit : ∀ j z, z y = b → f j z = j)
    (miss : ∀ z, z y ≠ b → f false z = f true z)
    (z : I → Bool) (j : Bool) :
    f j z = if z y = b then j else !b := by
  classical
  by_cases a : z y = b
  · rw [if_pos a,hit j z a]
  rw [if_neg a]
  let w := Function.update z y b
  have e : w y = b := by simp [w]
  have t := miss z a
  cases b with
  | false =>
    have le : w ≤ z := by
      intro i
      by_cases h : i = y
      · subst i
        rw [e]
        exact Bool.false_le _
      simp [w,Function.update_of_ne,h]
    have h := m true le
    rw [hit true w e] at h
    have g := le_antisymm (Bool.le_true _) h
    cases j <;> simp [t,g]
  | true =>
    have le : z ≤ w := by
      intro i
      by_cases h : i = y
      · subst i
        rw [e]
        exact Bool.le_true _
      simp [w,Function.update_of_ne,h]
    have h := m false le
    rw [hit false w e] at h
    have g := le_antisymm h (Bool.false_le _)
    cases j <;> simp [← t,g]

end Direct.Pilot
