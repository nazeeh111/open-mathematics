import Direct.TwinIdentify

/-! Recover the common outside position and evaluate a measured pair. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

namespace Section
variable {I : Type} {a b : Section I}

theorem common_pair (h : a.ordered b) (eq : ∀ u, a.signal u = b.signal u)
    (hit : ∃ u, a.signal u ≠ 0) (x : I → Bool) :
    a.key = b.key ∧
    ((a.value x = b.value x ∧ (a.value x = Square.both ∨ a.value x = Square.either)) ∨
       ((a.value x).small ∧ (b.value x).small)) := by
  have m := same_key h eq hit
  refine ⟨m,?_⟩
  have select (u : Bool) :
      ((a.face u = b.face u ∧ (a.face u = Square.both ∨ a.face u = Square.either)) ∨
        ((a.face u).small ∧ (b.face u).small)) := by
    by_cases z : a.signal u = 0
    · exact Or.inr ⟨Square.reduced (a.valid u) z,
        Square.reduced (b.valid u) ((eq u).symm.trans z)⟩
    refine Or.inl ⟨a.corner_nonzero z (eq u),?_⟩
    have e := Square.recover (a.valid u) z
    split at e
    · exact Or.inl e
    exact Or.inr e
  unfold value
  rw [m]
  cases b.key with
  | none => exact select false
  | some j => exact select (x j)

end Section

end Direct.Twin
