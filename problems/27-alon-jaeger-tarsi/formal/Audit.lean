import Generic

/-!
# Direct callers of the matrix theorems

The output conditions spell out matrix multiplication as sums.
-/

namespace AJT.Audit

theorem affine {K : Type} [Field K] [Fintype K] (n : ℕ)
    (size : 4 ≤ Fintype.card K) (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (A : Matrix (Fin n) (Fin n) K) (inv : IsUnit A) (a b : Fin n → K) :
    ∃ x : Fin n → K, (∀ j, x j ≠ a j) ∧ (∀ i, (∑ j, A i j * x j) ≠ b i) :=
  AJT.affine_except_five_seven size h5 h7 A inv a b

theorem original {K : Type} [Field K] [Fintype K] (n : ℕ)
    (size : 4 ≤ Fintype.card K) (h5 : Fintype.card K ≠ 5) (h7 : Fintype.card K ≠ 7)
    (A : Matrix (Fin n) (Fin n) K) (inv : IsUnit A) :
    ∃ x : Fin n → K, (∀ j, x j ≠ 0) ∧ (∀ i, (∑ j, A i j * x j) ≠ 0) :=
  AJT.nowhere_zero_except_five_seven size h5 h7 A inv

theorem at_prime {p : ℕ} [Fact p.Prime] (large : 11 ≤ p) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (inv : IsUnit A)
    (a b : Fin n → ZMod p) :
    ∃ x : Fin n → ZMod p, (∀ j, x j ≠ a j) ∧ (∀ i, (∑ j, A i j * x j) ≠ b i) :=
  AJT.prime_ge_eleven large A inv a b

#print axioms affine
#print axioms original
#print axioms at_prime
end AJT.Audit
