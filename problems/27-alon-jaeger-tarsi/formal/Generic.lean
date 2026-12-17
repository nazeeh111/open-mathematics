import MatrixWeights
import Generic.At11
import Generic.At13
import Generic.At17

/-!
# Affine and ordinary Alon–Jaeger–Tarsi outside field sizes five and seven

The proof handles arbitrary finite index types, including the empty type.
-/

namespace AJT
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]

theorem prime_ge_eleven {p : ℕ} [Fact p.Prime] (large : 11 ≤ p) :
    Avoids ι (ZMod p) := by
  by_cases high : 19 ≤ p
  · exact prime_field high
  have finiteCheck : ∀ n : Fin 19, 11 ≤ n.val → n.val.Prime →
      n.val = 11 ∨ n.val = 13 ∨ n.val = 17 := by decide +kernel
  have cases : p = 11 ∨ p = 13 ∨ p = 17 :=
    finiteCheck ⟨p,by omega⟩ large Fact.out
  rcases cases with rfl|rfl|rfl
  · exact Weights.Path.At11.affine
  · exact Weights.Path.At13.affine
  · exact Weights.Path.At17.affine

theorem affine_except_five_seven (size : 4 ≤ Fintype.card K)
    (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (A : Matrix ι ι K) (inv : IsUnit A) (a b : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) := by
  have goal : Avoids ι K := by
    apply any_field
    intro p hp eq
    apply prime_ge_eleven
    by_contra! small
    have finiteCheck : ∀ n : Fin 11, 4 ≤ n.val → n.val.Prime →
        n.val = 5 ∨ n.val = 7 := by decide +kernel
    have cases : p = 5 ∨ p = 7 :=
      finiteCheck ⟨p,small⟩ (show 4 ≤ p by omega) hp.out
    omega
  exact goal A inv a b

theorem nowhere_zero_except_five_seven (size : 4 ≤ Fintype.card K)
    (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (A : Matrix ι ι K) (inv : IsUnit A) :
    ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  affine_except_five_seven size h5 h7 A inv 0 0

#print axioms prime_ge_eleven
#print axioms affine_except_five_seven
#print axioms nowhere_zero_except_five_seven
end AJT
