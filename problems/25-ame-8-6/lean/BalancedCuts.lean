import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.NormNum

/-! Consequences of the balanced-cut equations for unrestricted complex tensors. -/

open scoped BigOperators Matrix

namespace AME86

/-- An alphabet of six symbols, with eight leg labels grouped into two blocks of four. -/
abbrev Block := Fin 4 → Fin 6
abbrev Legs := Fin 4 ⊕ Fin 4
abbrev Tensor := (Legs → Fin 6) → ℂ

/-- Assign four symbols to each side according to a chosen ordering of the legs. -/
def assignment (p : Equiv.Perm Legs) (ij : Block × Block) : Legs → Fin 6 :=
  fun k => Sum.elim ij.1 ij.2 (p.symm k)

def assignmentEquiv (p : Equiv.Perm Legs) : (Block × Block) ≃ (Legs → Fin 6) where
  toFun := assignment p
  invFun f := (fun i => f (p (Sum.inl i)), fun j => f (p (Sum.inr j)))
  left_inv := by
    intro ij
    ext k <;> simp [assignment]
  right_inv := by
    intro f
    funext k
    rcases h : p.symm k with i | j
    · have hk : p (Sum.inl i) = k := by rw [← h, p.apply_symm_apply]
      simp [assignment, h, hk]
    · have hk : p (Sum.inr j) = k := by rw [← h, p.apply_symm_apply]
      simp [assignment, h, hk]

/-- The entries are the scaled amplitudes, so the row Gram target is the identity. -/
def flatten (T : Tensor) (p : Equiv.Perm Legs) : Matrix Block Block ℂ :=
  Matrix.of fun i j => T (assignment p (i, j))

/-- Reverse the sides of an ordered balanced cut. -/
def opposite (p : Equiv.Perm Legs) : Equiv.Perm Legs :=
  (Equiv.sumComm (Fin 4) (Fin 4)).trans p

theorem flatten_opposite (T : Tensor) (p : Equiv.Perm Legs) :
    flatten T (opposite p) = (flatten T p)ᵀ := by
  ext i j
  change T (assignment (opposite p) (i, j)) = T (assignment p (j, i))
  congr 1
  funext k
  rcases h : p.symm k with x | x <;> simp [assignment, opposite, h]

/-- A cut with orthonormal rows also has orthonormal columns. -/
theorem columnGram (T : Tensor) (p : Equiv.Perm Legs)
    (h : flatten T p * (flatten T p)ᴴ = 1) :
    (flatten T p)ᴴ * flatten T p = 1 :=
  Matrix.mul_eq_one_comm.mp h

/-- Reversing a cut follows from the column Gram identity. -/
theorem rowGram_opposite (T : Tensor) (p : Equiv.Perm Legs)
    (h : flatten T p * (flatten T p)ᴴ = 1) :
    flatten T (opposite p) * (flatten T (opposite p))ᴴ = 1 := by
  rw [flatten_opposite]
  have h' := congrArg Matrix.transpose (columnGram T p h)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h'
  convert h' using 1

/-- One balanced-cut equation fixes the squared norm of the scaled amplitudes. -/
theorem normSq_sum (T : Tensor) (p : Equiv.Perm Legs)
    (h : flatten T p * (flatten T p)ᴴ = 1) :
    (∑ f : Legs → Fin 6, Complex.normSq (T f)) = 1296 := by
  rw [← (assignmentEquiv p).sum_comp (fun f => Complex.normSq (T f))]
  rw [Fintype.sum_prod_type]
  have row (i : Block) : (∑ j : Block, Complex.normSq (flatten T p i j)) = 1 := by
    have hi := congrFun (congrFun h i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hi
    have hreal := congrArg Complex.reAddGroupHom hi
    simpa only [map_sum, Complex.coe_reAddGroupHom, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.one_re] using hreal
  change (∑ i : Block, ∑ j : Block, Complex.normSq (flatten T p i j)) = 1296
  simp [row, Fintype.card_fun]

/-- Divide the scaled amplitudes by the square root of the balanced dimension. -/
noncomputable def normalize (T : Tensor) : Tensor := fun f => (36 : ℂ)⁻¹ * T f

theorem normalize_normSq_sum (T : Tensor) (p : Equiv.Perm Legs)
    (h : flatten T p * (flatten T p)ᴴ = 1) :
    (∑ f : Legs → Fin 6, Complex.normSq (normalize T f)) = 1 := by
  simp only [normalize, map_mul, map_inv₀, ← Finset.mul_sum]
  rw [normSq_sum T p h]
  have h36 : Complex.normSq (36 : ℂ) = 1296 := by
    rw [show (36 : ℂ) = (↑(36 : ℕ) : ℂ) by norm_num, Complex.normSq_natCast]
    norm_num
  rw [h36]
  norm_num

/-- The reduced matrix of the normalized tensor is the identity divided by 1296. -/
theorem normalize_rowGram (T : Tensor) (p : Equiv.Perm Legs)
    (h : flatten T p * (flatten T p)ᴴ = 1) :
    flatten (normalize T) p * (flatten (normalize T) p)ᴴ = (1296 : ℂ)⁻¹ • 1 := by
  have hs : flatten (normalize T) p = (36 : ℂ)⁻¹ • flatten T p := rfl
  have hc : star ((36 : ℂ)⁻¹) = (36 : ℂ)⁻¹ := by
    simp
  rw [hs, Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h]
  congr 1
  norm_num

end AME86

#print axioms AME86.rowGram_opposite
#print axioms AME86.normSq_sum
#print axioms AME86.normalize_normSq_sum
#print axioms AME86.normalize_rowGram
