import CubeObstruction

open FormulaAvoidability
open FormulaAvoidability.CubeCertificate

example {w : List Bool} (length : w.length = 50) : FiniteBad w :=
  finite_obstruction_fifty length

example {w : Nat → Fin 2} (avoids : Avoids w) : ∃ bit : Fin 2, Factor w [bit, bit, bit] := by
  classical
  by_cases triple : ∃ bit : Fin 2, Factor w [bit, bit, bit]
  · exact triple
  · exact False.elim (avoids (occurs_of_no_constant_triple (fun bit factor => triple ⟨bit, factor⟩)))
