import Transpose

/-!
# Removing an added copy

In the central polynomial space a generating product leaves a spanning
complement. If it selected the added vector, that complement uses only
original positions. This file works over an arbitrary field.
-/
noncomputable section
namespace AJT.Surplus
open Finset MvPolynomial AJT.WangYang

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]

private lemma from_span (E : J → I → K) (s : Finset J)
    (v : I → K) (hv : v ∈ Submodule.span K (E '' {j | j ∉ s}))
    (e : I →₀ ℕ) (P : MvPolynomial I K)
    (zero : ∀ j ∉ s, coeff e (lin (E j) * P) = 0) :
    coeff e (lin v * P) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    exact zero j hj
  | zero =>
    simp [lin_coeff]
  | add a b _ _ ha hb =>
    rw [lin_coeff] at ha hb ⊢
    simp only [Pi.add_apply, add_mul, sum_add_distrib, ha, hb, zero_add]
  | smul a b _ hb =>
    rw [lin_coeff] at hb ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb, mul_zero]

/-- Replace only the added factor. Unused positions may represent
identical vectors. No independence of the unused positions is needed. -/
theorem replace_copy [DecidableEq J] (E : J → I → K) (s : Finset J)
    (v : I → K) (hv : v ∈ Submodule.span K (E '' {j | j ∉ s}))
    (e : I →₀ ℕ)
    (nz : coeff e (lin v * ∏ j ∈ s, lin (E j)) ≠ 0) :
    ∃ x ∉ s, coeff e (∏ j ∈ insert x s, lin (E j)) ≠ 0 := by
  by_contra! bad
  apply nz
  apply from_span E s v hv
  intro j hj
  rw [← prod_insert hj (f := fun x => lin (E x))]
  exact bad j hj

/-- The inside threshold in the one-copy quotient, after clearing
the denominator five. The first additional copy is essential. -/
theorem vanishing_bound (r Q t d : ℤ) (missed : 2 ≤ Q) (started : 1 ≤ t)
    (inside : d ≤ Q-1) :
    5*d < 10*(r-1) - 2*(5*r-3*Q-t-1) := by omega

theorem dual_bound (c size rank : ℕ) (hk : c+rank ≤ size)
    (sparse : size ≤ 2*rank+1) : 2*c ≤ size+1 := by omega

#print axioms replace_copy
#print axioms vanishing_bound
#print axioms dual_bound
end AJT.Surplus
end
