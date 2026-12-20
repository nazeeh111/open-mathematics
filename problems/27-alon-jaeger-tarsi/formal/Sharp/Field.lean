import Sharp.Seven
import MatrixWeights.Transfer

/-!
# Affine Alon–Jaeger–Tarsi for fields of order at least four other than five
-/
namespace AJT
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]

theorem prime_ge_seven {p : ℕ} [Fact p.Prime] (large : 7 ≤ p) :
    Avoids ι (ZMod p) := by
  intro A inv a b
  obtain ⟨x,hx,hy,_⟩ := Seven.two_extra large A inv a b
    (fun e : Empty => e.elim) (fun e => e.elim) (fun e => e.elim) (by simp)
  exact ⟨x,hx,hy⟩

theorem affine_except_five (size : 4 ≤ Fintype.card K) (h5 : Fintype.card K ≠ 5)
    (A : Matrix ι ι K) (inv : IsUnit A) (a b : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, (∑ j, A i j * x j) ≠ b i) := by
  have goal : Avoids ι K := by
    apply any_field
    intro p hp eq
    apply prime_ge_seven
    by_contra! small
    have finiteCheck : ∀ n : Fin 7, 4 ≤ n.val → n.val.Prime →
        n.val = 5 := by decide +kernel
    have h := finiteCheck ⟨p,small⟩ (show 4 ≤ p by omega) hp.out
    change p = 5 at h
    omega
  exact goal A inv a b

theorem nowhere_zero_except_five (size : 4 ≤ Fintype.card K) (h5 : Fintype.card K ≠ 5)
    (A : Matrix ι ι K) (inv : IsUnit A) :
    ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, (∑ j, A i j * x j) ≠ 0) :=
  affine_except_five size h5 A inv 0 0

#print axioms prime_ge_seven
#print axioms affine_except_five
#print axioms nowhere_zero_except_five
end AJT
