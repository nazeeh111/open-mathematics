import Direct.RepeatLaws

/-!
# Lists admitted on shrinking sets

A family is indexed by a finite set of objects. Every object specifies its
own complete list and witness. Only the tables have to agree on prefixes.
The positions of a witness need not be known when a table is chosen.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists

variable (I : Type) [DecidableEq I] [Fintype I]

/-- A precise finite version of the list theorem with thresholds in bits.
The empty list and the empty ground set are allowed. -/
def ListCounting : Prop :=
  ∀ (J A : Type) [Fintype J] (U : Finset A) (t : ℕ)
    (w : A → Fin t → J) (S : A → Fin t → Finset I)
    (p : A → Fin t → J → Finset I → ℝ) (l : Fin t → ℕ),
    (∀ a ∈ U, ∀ b ∈ U, (∀ h, w a h = w b h) → a = b) →
    (∀ a ∈ U, ∀ b ∈ U, ∀ h, (∀ k, k < h → w a k = w b k) → p a h = p b h) →
    (∀ a ∈ U, ∀ h j x, 0 ≤ p a h j x) →
    (∀ a ∈ U, ∀ h x, (∑ j, p a h j x) ≤ 1) →
    (∀ a ∈ U, ∀ h k, h ≤ k → S a k ⊆ S a h) →
    (∀ a ∈ U, ∀ h, 1 ≤ (2 : ℝ)^(l h) * avg (S a h) (p a h (w a h))) →
    U.card ≤ 2^(3 * Fintype.card I + 2 * ∑ h, l h)

end Direct.Repetition.Lists
