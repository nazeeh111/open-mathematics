import Std.Tactic
import Std.Internal.Rat

namespace LOCC
namespace FlagExample

abbrev Triple := Fin 3 → Int

private def triple (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

def gram100 : Fin 3 → Triple :=
  triple (triple 100 50 (-50)) (triple 50 100 47) (triple (-50) 47 100)

def weightNumerators : Triple := triple 47 50 50

def vCoefficients : Triple := triple 0 1 1

def dot (a b : Triple) : Int := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def frameCoefficients (i : Fin 3) : Int :=
  2 * weightNumerators i * dot (gram100 i) vCoefficients

theorem weight_normalization :
    weightNumerators 0 + weightNumerators 1 + weightNumerators 2 = 147 := by
  decide

theorem gram_times_v :
    ∀ i : Fin 3, dot (gram100 i) vCoefficients = (if i = 0 then 0 else 147) := by
  decide

theorem frame_coefficients :
    ∀ i : Fin 3, frameCoefficients i = 147 * 100 * vCoefficients i := by
  decide

/-- Equal coefficients give the same combination for any three vectors
    equipped with an integer scalar action and addition. -/
theorem frame_reconstruction {V : Type} [Add V]
    (scale : Int → V → V) (vectors : Fin 3 → V) :
    scale (frameCoefficients 0) (vectors 0) +
        scale (frameCoefficients 1) (vectors 1) +
        scale (frameCoefficients 2) (vectors 2) =
      scale (147 * 100 * vCoefficients 0) (vectors 0) +
        scale (147 * 100 * vCoefficients 1) (vectors 1) +
        scale (147 * 100 * vCoefficients 2) (vectors 2) := by
  simp only [frame_coefficients]

theorem perturbation_gap : (3 : Std.Internal.Rat) / 25 < 1 / 4 := by
  decide

end FlagExample
end LOCC
