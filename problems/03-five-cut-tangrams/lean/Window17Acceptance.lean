import Window17
import WindowAlphabet
import SourceDistance

namespace Tangrams.ConcreteWindow17

/-- The seventeen-letter source and concrete window condition are checked in
Lean. The local paired-factor test is the remaining hypothesis. -/
theorem five_letter_upper (localAvoidance : Upper.LocalAvoidance code) :
    ∃ w : Nat → Fin 5, InfiniteAvoids w 5 :=
  WindowAlphabet.exists_infinite_avoider
    (fun _ _ => Nat.mod_lt _ (by decide)) anchored localAvoidance
    (Source.exists_source_distance (by decide : 17 ≤ 17))

#print axioms five_letter_upper
end Tangrams.ConcreteWindow17
