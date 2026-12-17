import MatrixWeights.Transfer
import MatrixWeights.Alphabets
import MatrixWeights.Prime19
import MatrixWeights.Prime23
import MatrixWeights.Prime29
import MatrixWeights.Prime31

/-!
# The Alon–Jaeger–Tarsi assertion outside five remaining field sizes

The two exclusions at a coordinate may be prescribed separately. Setting
both forbidden vectors to zero gives the original homogeneous conclusion.
-/

namespace AJT
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]

/-- The four matrix constructions together with the scalar range of Peng and Wu. -/
theorem prime_field {p : ℕ} [Fact p.Prime] (large : 19 ≤ p) :
    Avoids ι (ZMod p) := by
  by_cases high : 37 ≤ p
  · exact Weights.above high
  have finiteCheck : ∀ n : Fin 37, 19 ≤ n.val → n.val.Prime →
      n.val = 19 ∨ n.val = 23 ∨ n.val = 29 ∨ n.val = 31 := by decide +kernel
  have cases : p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 :=
    finiteCheck ⟨p,by omega⟩ large Fact.out
  rcases cases with rfl|rfl|rfl|rfl
  · exact Weights.P19.affine
  · exact Weights.P23.affine
  · exact Weights.P29.affine
  · exact Weights.P31.affine

/-- All finite fields of order at least four apart from the five indicated primes. -/
theorem affine (size : 4 ≤ Fintype.card K)
    (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (h11 : Fintype.card K ≠ 11) (h13 : Fintype.card K ≠ 13) (h17 : Fintype.card K ≠ 17)
    (A : Matrix ι ι K) (inv : IsUnit A) (a b : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) := by
  have goal : Avoids ι K := by
    apply any_field
    intro p hp eq
    apply prime_field
    by_contra! small
    have finiteCheck : ∀ n : Fin 19, 4 ≤ n.val → n.val.Prime →
        n.val = 5 ∨ n.val = 7 ∨ n.val = 11 ∨ n.val = 13 ∨ n.val = 17 := by decide +kernel
    have cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 :=
      finiteCheck ⟨p,small⟩ (show 4 ≤ p by omega) hp.out
    omega
  exact goal A inv a b

theorem nowhere_zero (size : 4 ≤ Fintype.card K)
    (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (h11 : Fintype.card K ≠ 11) (h13 : Fintype.card K ≠ 13) (h17 : Fintype.card K ≠ 17)
    (A : Matrix ι ι K) (inv : IsUnit A) :
    ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  affine size h5 h7 h11 h13 h17 A inv 0 0

#print axioms prime_field
#print axioms affine
#print axioms nowhere_zero
end AJT
