import Direct.PilotTrace

/-! An exact test of each leaf of an increasing target uses one extreme word. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I] {t : Test I} {x : I → Bool}
    {f : (I → Bool) → Bool}

/-- Set the untested bits opposite to this leaf's answer. -/
def corner (t : Test I) (x : I → Bool) : I → Bool :=
  fun i => if i ∈ t.seen x then x i else !(t.run x)

theorem stays (t : Test I) (x : I → Bool) :
    t.run x = t.run (corner t x) :=
  Test.agrees fun _ h => by rw [corner,if_pos h]

theorem certify (up : Monotone f) (one : f (corner t x) = t.run x) :
    t.run x = f x := by
  cases e : t.run x with
  | false =>
    have h : x ≤ corner t x := by
      intro i
      simp only [corner,e,Bool.not_false]
      split
      · exact le_rfl
      exact Bool.le_true _
    have c := up h
    rw [one,e] at c
    exact le_antisymm (Bool.false_le _) c
  | true =>
    have h : corner t x ≤ x := by
      intro i
      simp only [corner,e,Bool.not_true]
      split
      · exact le_rfl
      exact Bool.false_le _
    have c := up h
    rw [one,e] at c
    exact le_antisymm c (Bool.le_true _)

theorem exact_by_corners (up : Monotone f) :
    (∀ y, f (corner t y) = t.run y) ↔ (∀ y, t.run y = f y) := by
  constructor
  · intro h y
    exact certify up (h y)
  intro h y
  exact (h (corner t y)).symm.trans (stays t y).symm

end Direct.Twin
