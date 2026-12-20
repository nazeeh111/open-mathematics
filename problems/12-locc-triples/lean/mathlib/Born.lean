import UnitaryReduction
import PhysicalTree

/-!
Probability-level statement in unscaled bipartite coefficient matrices.
The first subsystem acts on the right by transpose.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

/-- A four-outcome, binary, binary sequence of messages and a three-label
    local readout. The output probability is the sum of squared moduli over
    the terminal state coefficients, for each possible input separately. -/
def measured (X : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ A : Fin 4 → Gate, ∃ B : Fin 4 → Fin 2 → Gate,
  ∃ C : Fin 4 → Fin 2 → Fin 2 → Gate, ∃ D : Fin 4 → Fin 2 → Fin 2 → Fin 3 → Gate,
    (∑ a, (A a)ᴴ * A a = 1) ∧
    (∀ a, ∑ b, (B a b)ᴴ * B a b = 1) ∧
    (∀ a b, ∑ c, (C a b c)ᴴ * C a b c = 1) ∧
    (∀ a b c, ∑ j, (D a b c j)ᴴ * D a b c j = 1) ∧
    (∀ i j, (∑ a, ∑ b, ∑ c, ∑ s, ∑ r, Complex.normSq
      ((D a b c j * B a b * X i * (C a b c * A a)ᵀ) r s)) =
        if j = i then 1 else 0)

/-- Pass from the matrix equations for an exact tree to operational success. -/
theorem exact_to_measured {U : Input} (orth : orthogonalUnitaries U)
    (tree : exactTree U) : measured (fun i => (1/2:ℂ) • U i) := by
  obtain ⟨K,completeK,success⟩ := tree
  refine ⟨fun a => K (.a₀ a),fun a b => K (.b₁ a b),fun a b c => K (.a₂ a b c),
    fun a b c j => K (.b₃ a b c j),completeK.1,completeK.2.1,
    completeK.2.2.1,completeK.2.2.2,?_⟩
  intro i j
  apply Complex.ofReal_injective
  simpa only [probability,branch,weight_formula,Complex.ofReal_sum,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using
    probability_identity orth completeK success i j

/-- Multiplying an original normalized maximally entangled state by two
    gives precisely the unitary encoding used by the construction. -/
theorem state_encoding {X : Input}
    (maxEntangled : ∀ i, (X i)ᴴ * X i = (1/4:ℂ) • (1:Gate))
    (orthogonal : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0) :
    orthogonalUnitaries (fun i => (2:ℂ) • X i) := by
  constructor
  · intro i
    change ((2:ℂ) • X i)ᴴ * ((2:ℂ) • X i) = 1
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,maxEntangled,
      smul_smul,smul_smul]
    norm_num
  · intro i j ne
    change trace (((2:ℂ) • X i)ᴴ * ((2:ℂ) • X j)) = 0
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      trace_smul,trace_smul,orthogonal i j ne,smul_zero,smul_zero]

theorem encoding_cancel (X : Input) :
    (fun i => (1/2:ℂ) • ((2:ℂ) • X i)) = X := by
  funext i
  rw [smul_smul]
  norm_num

theorem prescribed_to_states
    (both : ∀ U : Input, orthogonalUnitaries U → exactTree U ∧ exactTree (swapInput U))
    (X : Input)
    (maxEntangled : ∀ i, (X i)ᴴ * X i = (1/4:ℂ) • (1:Gate))
    (orthogonal : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0) :
    measured X ∧ measured (fun i => (X i)ᵀ) := by
  have encoded := state_encoding maxEntangled orthogonal
  obtain ⟨a,b⟩ := both _ encoded
  constructor
  · have good := exact_to_measured encoded a
    rwa [encoding_cancel] at good
  · have good := exact_to_measured (swap_orthogonal encoded) b
    simpa only [swapInput,transpose_smul,encoding_cancel] using good

end
#print axioms exact_to_measured
#print axioms state_encoding
#print axioms prescribed_to_states
end LOCC.QuquartTree
