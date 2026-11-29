import Window
import WindowAlphabet

namespace Tangrams.ConcreteWindow

/-- Only the local paired-factor test and the eleven-letter Dejean theorem
remain as hypotheses for this codebook. -/
theorem five_letter_upper
    (localAvoidance : Upper.LocalAvoidance code)
    (sourceExists : ∃ source : Nat → Fin 11, Upper.SourceDistance source) :
    ∃ w : Nat → Fin 5, InfiniteAvoids w 5 :=
  WindowAlphabet.exists_infinite_avoider
    (fun _ _ => Nat.mod_lt _ (by decide)) anchored localAvoidance sourceExists

#print axioms five_letter_upper
end Tangrams.ConcreteWindow
