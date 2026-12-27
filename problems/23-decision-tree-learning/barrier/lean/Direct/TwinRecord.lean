import Direct.TwinSquare

/-! Sections on a pair with at most one additional input. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

structure Section (I : Type) where
  key : Option I
  lo : Square
  hi : Square
  validLo : lo.increasing
  validHi : hi.increasing
  inc : lo.below hi
  essential : key = none ↔ lo = hi

namespace Section
variable {I : Type} (a : Section I)

def face (u : Bool) : Square := if u then a.hi else a.lo

def value (x : I → Bool) : Square :=
  match a.key with
  | none => a.lo
  | some i => a.face (x i)

def signal (u : Bool) := (a.face u).delta

def ordered (b : Section I) : Prop := ∀ x, (a.value x).below (b.value x)

theorem at_corner (u : Bool) : a.value (fun _ => u) = a.face u := by
  unfold value
  cases h : a.key with
  | none =>
    have q := a.essential.mp h
    cases u <;> simp [face,q]
  | some i => rfl

theorem valid (u : Bool) : (a.face u).increasing := by
  cases u
  · exact a.validLo
  exact a.validHi

theorem plain {u : Bool} (all : a.key = none) :
    a.face u = a.lo := by
  cases u
  · rfl
  exact (a.essential.mp all).symm

theorem support {u : Bool} (active : a.signal u ≠ 0) :
    a.key = none ↔ a.signal false = a.signal true := by
  rw [a.essential]
  change a.lo = a.hi ↔ a.lo.delta = a.hi.delta
  refine ⟨fun e => congrArg Square.delta e, fun e => ?_⟩
  apply Square.measured a.validLo a.validHi e
  cases u
  · exact active
  rw [e]
  exact active

theorem corner_nonzero {b : Section I} {u : Bool} (active : a.signal u ≠ 0)
    (equal : a.signal u = b.signal u) : a.face u = b.face u :=
  Square.measured (a.valid u) (b.valid u) equal active

end Section

end Direct.Twin
