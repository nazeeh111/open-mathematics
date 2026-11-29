import Std.Tactic

namespace LOCC
namespace BlockDilation

/-- A two-by-two block matrix, with the blocks themselves as entries. -/
structure Blocks (A : Type) where
  upperLeft : A
  upperRight : A
  lowerLeft : A
  lowerRight : A

def multiply [Add A] [Mul A] (a b : Blocks A) : Blocks A :=
  ⟨a.upperLeft * b.upperLeft + a.upperRight * b.lowerLeft,
   a.upperLeft * b.upperRight + a.upperRight * b.lowerRight,
   a.lowerLeft * b.upperLeft + a.lowerRight * b.lowerLeft,
   a.lowerLeft * b.upperRight + a.lowerRight * b.lowerRight⟩

def blockAdjoint (adjoint : A → A) (a : Blocks A) : Blocks A :=
  ⟨adjoint a.upperLeft, adjoint a.lowerLeft,
   adjoint a.upperRight, adjoint a.lowerRight⟩

def dilation [Zero A] (adjoint : A → A) (a : A) : Blocks A :=
  ⟨0, a, adjoint a, 0⟩

theorem dilation_hermitian [Zero A] (adjoint : A → A)
    (adjoint_zero : adjoint 0 = 0)
    (adjoint_involutive : ∀ a, adjoint (adjoint a) = a) (a : A) :
    blockAdjoint adjoint (dilation adjoint a) = dilation adjoint a := by
  simp [blockAdjoint, dilation, adjoint_zero, adjoint_involutive]

/-- Commuting dilations are equivalent to Hermiticity of both cross products.
    The hypotheses are the zero rules and the adjoint laws used in the proof. -/
theorem commute_iff_cross_hermitian [Zero A] [Add A] [Mul A]
    (adjoint : A → A) (adjoint_involutive : ∀ a, adjoint (adjoint a) = a)
    (adjoint_mul : ∀ a b, adjoint (a * b) = adjoint b * adjoint a)
    (zero_mul : ∀ a : A, 0 * a = 0) (mul_zero : ∀ a : A, a * 0 = 0)
    (zero_add : ∀ a : A, 0 + a = a) (add_zero : ∀ a : A, a + 0 = a)
    (a b : A) :
    multiply (dilation adjoint a) (dilation adjoint b) =
        multiply (dilation adjoint b) (dilation adjoint a) ↔
      adjoint (adjoint a * b) = adjoint a * b ∧
        adjoint (a * adjoint b) = a * adjoint b := by
  simp only [multiply, dilation, zero_mul, mul_zero, zero_add, add_zero,
    adjoint_mul, adjoint_involutive]
  constructor
  · intro h
    exact ⟨(congrArg Blocks.lowerRight h).symm, (congrArg Blocks.upperLeft h).symm⟩
  · rintro ⟨hLower, hUpper⟩
    rw [hLower, hUpper]

end BlockDilation
end LOCC
