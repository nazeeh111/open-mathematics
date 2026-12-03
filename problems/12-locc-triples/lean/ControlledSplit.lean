import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix

namespace LOCC.ControlledSplit

abbrev BlochVector := Fin 3 → ℝ
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev ControlledMatrix := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def dot (a b : BlochVector) : ℝ := a 0*b 0 + a 1*b 1 + a 2*b 2

def bloch (v : BlochVector) : QubitMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ)*Complex.I;
     (v 0 : ℂ) + (v 1 : ℂ)*Complex.I, -(v 2 : ℂ)]

theorem opposite_control_norms (a b : BlochVector)
    (perpendicular : dot a b = 0) (total : dot a a + dot b b = 1) :
    dot (a+b) (a+b) = 1 ∧ dot (a-b) (a-b) = 1 := by
  constructor
  · have expansion : dot (a+b) (a+b) = dot a a + dot b b + 2*dot a b := by
      unfold dot
      simp only [Pi.add_apply]
      ring
    rw [expansion, total, perpendicular, mul_zero, add_zero]
  · have expansion : dot (a-b) (a-b) = dot a a + dot b b - 2*dot a b := by
      unfold dot
      simp only [Pi.sub_apply]
      ring
    rw [expansion, total, perpendicular, mul_zero, sub_zero]

theorem bloch_hermitian (v : BlochVector) : (bloch v)ᴴ = bloch v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I, sub_eq_add_neg]

theorem bloch_trace_zero (v : BlochVector) : bloch v 0 0 + bloch v 1 1 = 0 := by
  simp [bloch]

theorem bloch_square (v : BlochVector) :
    bloch v * bloch v = (dot v v : ℂ) • (1 : QubitMatrix) := by
  unfold bloch
  rw [Matrix.mul_fin_two]
  have imaginary_square : Complex.I^2 = -1 := by rw [pow_two, Complex.I_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dot, Matrix.smul_apply, Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_mul] <;>
    ring_nf <;> rw [imaginary_square] <;> ring

/-- The controlled involution in a ±k eigenbasis for the first qubit. -/
def controlled (a b : BlochVector) : ControlledMatrix :=
  Matrix.fromBlocks (bloch (a+b)) 0 0 (bloch (a-b))

theorem controlled_hermitian (a b : BlochVector) :
    (controlled a b)ᴴ = controlled a b := by
  simp [controlled, Matrix.fromBlocks_conjTranspose, bloch_hermitian]

theorem controlled_involution (a b : BlochVector)
    (perpendicular : dot a b = 0) (total : dot a a + dot b b = 1) :
    controlled a b * controlled a b = 1 := by
  obtain ⟨hplus, hminus⟩ := opposite_control_norms a b perpendicular total
  simp only [controlled, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, bloch_square, hplus, hminus, Complex.ofReal_one, one_smul,
    Matrix.fromBlocks_one]

noncomputable def plusEffect {n : Type*} [DecidableEq n] (J : Matrix n n ℂ) : Matrix n n ℂ :=
  (1/2 : ℂ) • (1 + J)

theorem plusEffect_hermitian {n : Type*} [DecidableEq n] (J : Matrix n n ℂ)
    (hermitian : Jᴴ = J) : (plusEffect J)ᴴ = plusEffect J := by
  simp [plusEffect, Matrix.conjTranspose_smul, hermitian, Complex.star_def]

theorem plusEffect_idempotent {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)
    (involution : J * J = 1) : plusEffect J * plusEffect J = plusEffect J := by
  have square : (1+J)*(1+J) = (2 : ℂ) • (1+J) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, involution, two_smul]
    rw [add_comm J 1]
  simp only [plusEffect, Matrix.smul_mul, Matrix.mul_smul, square, smul_smul]
  norm_num

theorem qubit_effect_diagonal_sum (v : BlochVector) :
    plusEffect (bloch v) 0 0 + plusEffect (bloch v) 1 1 = 1 := by
  simp [plusEffect, bloch, Matrix.smul_apply, Matrix.one_apply]
  ring

/-- Each diagonal block of the split effect is its own qubit effect. -/
theorem controlled_plus_blocks (a b : BlochVector) :
    plusEffect (controlled a b) =
      Matrix.fromBlocks (plusEffect (bloch (a+b))) 0 0 (plusEffect (bloch (a-b))) := by
  ext i j
  cases i <;> cases j <;>
    simp [plusEffect, controlled, Matrix.smul_apply, Matrix.one_apply, mul_add, mul_ite]

theorem complementary_effects_sum {n : Type*} [DecidableEq n] (J : Matrix n n ℂ) :
    plusEffect J + plusEffect (-J) = 1 := by
  ext i j
  simp [plusEffect, Matrix.smul_apply]
  ring

/-- Every linear overlap constraint vanishing on the identity and J
    vanishes on both outcomes. This applies separately to each real
    and imaginary trace equation after restricting scalars. -/
theorem split_preserves_linear_overlaps {n : Type*} [DecidableEq n] (J : Matrix n n ℂ)
    (overlap : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (identity_zero : overlap 1 = 0) (sign_zero : overlap J = 0) :
    overlap (plusEffect J) = 0 ∧ overlap (plusEffect (-J)) = 0 := by
  simp [plusEffect, identity_zero, sign_zero]

#print axioms opposite_control_norms
#print axioms bloch_hermitian
#print axioms bloch_trace_zero
#print axioms bloch_square
#print axioms controlled_hermitian
#print axioms controlled_involution
#print axioms plusEffect_hermitian
#print axioms plusEffect_idempotent
#print axioms qubit_effect_diagonal_sum
#print axioms controlled_plus_blocks
#print axioms complementary_effects_sum
#print axioms split_preserves_linear_overlaps

end LOCC.ControlledSplit
