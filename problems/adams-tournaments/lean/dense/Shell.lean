import PathBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The certificate inequality on arbitrary Boolean inputs and the passage
from a decomposition of path differences to a single actual reversal.
The identification of the coefficient tables and the enumeration of
profiles are external to this file.
-/
namespace Adam.Shell
open Finset OMA.S_opg_adams_conjecture OMA.AdamBridge
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype ι]

/-- A square-free monomial at the Boolean input whose ones form E. -/
def value (E M : Finset α) : ℕ := if M ⊆ E then 1 else 0

theorem divisor {E M N : Finset α} (h : N ⊆ M) : value E M ≤ value E N := by
  unfold value
  by_cases hm : M ⊆ E
  · simp [hm, Subset.trans h hm]
  · simp [hm]

/-- Transfer the positive coefficients to negative divisors. -/
theorem cover (E : Finset α) (M : ι → Finset α)
    (p q : ι → ℕ) (f : ι → ι → ℕ)
    (supply : ∀ i, ∑ j, f i j = p i)
    (capacity : ∀ j, ∑ i, f i j ≤ q j)
    (links : ∀ i j, f i j ≠ 0 → M j ⊆ M i) :
    ∑ i, p i * value E (M i) ≤ ∑ j, q j * value E (M j) := by
  calc
    _ = ∑ i, ∑ j, f i j * value E (M i) := by
      apply sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, supply]
    _ ≤ ∑ i, ∑ j, f i j * value E (M j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases e : f i j = 0
      · simp [e]
      · exact Nat.mul_le_mul_left _ (divisor (links i j e))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (capacity j)

/-- Apply the cover on each record. The two sides of split allow
cancellation of equal terms before constructing the certificate. -/
theorem descent {n : ℕ} {ρ : Type*} [Fintype ρ]
    (T : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i))
    (x : Fin n) (H : Finset (Fin n)) (hne : H.Nonempty) (arcs : ∀ y ∈ H, T x y)
    (E : ρ → Finset α) (M : ι → Finset α)
    (p q : ρ → ι → ℕ) (f : ρ → ι → ι → ℕ)
    (split : (∑ y ∈ H, pathCount T x y) + (∑ r, ∑ j, q r j * value (E r) (M j)) =
      (∑ y ∈ H, pathCount T y x) + (∑ r, ∑ i, p r i * value (E r) (M i)))
    (supply : ∀ r i, ∑ j, f r i j = p r i)
    (capacity : ∀ r j, ∑ i, f r i j ≤ q r j)
    (links : ∀ r i j, f r i j ≠ 0 → M j ⊆ M i) :
    ∃ y ∈ H, (cycles (reverse T x y)).ncard < (cycles T).ncard := by
  have h : (∑ r, ∑ i, p r i * value (E r) (M i)) ≤
      ∑ r, ∑ j, q r j * value (E r) (M j) :=
    sum_le_sum fun r _ => cover _ _ _ _ (f r) (supply r) (capacity r) (links r)
  by_contra! bad
  have bigger : (∑ y ∈ H, pathCount T y x) < ∑ y ∈ H, pathCount T x y := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro y hy
    have h1 := bad y hy
    have h2 := gain_identity_int T hirr ht x y (arcs y hy)
    omega
  omega

end
end Adam.Shell
