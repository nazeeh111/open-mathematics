import Direct.RepeatPruneMass

/-!
# Faces at the start of a phase

A phase records the questions asked since the previous phase. Its
candidate list depends only on the answers from strictly earlier phases.
-/

namespace Direct.Fit
open Repetition.Cut

/-- The face available before any question of phase `h` is asked.
The tag at an unpinned coordinate is immaterial. -/
def before {I : Type} {q : ℕ} (F : Face I) (tag : I → Fin q) (h : Fin q) : Face I :=
  fun i => if tag i < h then F i else none

end Direct.Fit
