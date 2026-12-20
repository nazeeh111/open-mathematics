import Transfer
import Mathlib.Algebra.Field.ZMod

/-! Match both matrix quantifiers against the usual multiplication on
column vectors. Neither statement assumes a proof of the matrix conjecture. -/
namespace AJT.Fibres

theorem coordinateIff (n : ℕ) (K : Type) [Field K] [Fintype K]
    (size : 4 ≤ Fintype.card K) :
    (∀ A : Matrix (Fin n) (Fin n) K, IsUnit A →
      ∃ x : Fin n → K, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0)) ↔
    (∀ A : Matrix (Fin n) (Fin n) K, IsUnit A → ∀ a b : Fin n → K,
      ∃ x : Fin n → K, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i)) :=
  matrixIff (ι := Fin n) (K := K) (by omega)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 500000 in
theorem quinaryIff (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit A →
      ∃ x : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0)) ↔
    (∀ A : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit A → ∀ a b : Fin n → ZMod 5,
      ∃ x : Fin n → ZMod 5, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i)) :=
  by
    have size : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
    exact coordinateIff n (ZMod 5) size

#print axioms coordinateIff
#print axioms quinaryIff
end AJT.Fibres
