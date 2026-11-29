import BoxTree
import MaskIndexData
import RangeCoverConcrete
import ResidualFlags

namespace Tangrams.Certificate
open Upper Boxes
open ConcreteWindow17 (code)

def nextLetter (a : Fin 17) : Fin 17 := ⟨(a.val+1)%17, by omega⟩

theorem distinct_next (a : Fin 17) : a ≠ nextLetter a := by
  intro same
  have := congrArg Fin.val same
  dsimp [nextLetter] at this
  omega

def checked (a b : Fin 17) (interior : Bool) (t : Boxes.Tree) : Bool :=
  verify (probe MaskIndexConcrete.row MaskIndexConcrete.index a b)
    (Exceptional.flag a b) t &&
  (ConcreteRange.intervals a b interior).all (fun c => t.covers c.1 c.2)

def Certified (a b : Fin 17) (interior : Bool) : Prop :=
  ∃ t, checked a b interior t = true

end Tangrams.Certificate
