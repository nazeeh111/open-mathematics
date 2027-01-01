import Direct.RepeatCoin
import Direct.RepeatMeasure
import Direct.RepeatInverse
import Direct.RepeatRow
import Direct.RepeatSlices
import Direct.RepeatSplit
import Direct.RepeatCross
import Direct.RepeatShrink
import Direct.RepeatTelescope

/-!
# Counting lists with a chain of free sets

The tables, alphabet, lists and witnesses are arbitrary finite data.
Each question sees the earlier symbols. The witnesses are allowed to
depend on the entire list. We compose the distributional identities,
the inequality for one coordinate, the inverse-mean estimate, the
transport comparison and the cost induction without additional hypotheses.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Lists

/-- The integer-threshold form used in the decision tree search. -/
theorem nested_lists (I : Type) [DecidableEq I] [Fintype I] : ListCounting I := by
  have law := measure_laws I
  have sl := slice_laws I law
  have inv := inverse_means I law coin_estimate
  have row := row_estimate I law inv
  have cmp := compare_cost I law sl
  exact telescope_count I (split_cost I law sl row)
    (shrink_law I law sl cmp) (end_costs I law sl cmp)

/-- Uniform threshold for every outside question. -/
theorem uniform_lists {I J A : Type} [DecidableEq I] [Fintype I] [Fintype J]
    (U : Finset A) {t L : ℕ} (w : A → Fin t → J) (S : A → Fin t → Finset I)
    (p : A → Fin t → J → Finset I → ℝ)
    (unique : ∀ a ∈ U, ∀ b ∈ U, (∀ h, w a h = w b h) → a = b)
    (past : ∀ a ∈ U, ∀ b ∈ U, ∀ h, (∀ k, k < h → w a k = w b k) → p a h = p b h)
    (nonneg : ∀ a ∈ U, ∀ h j x, 0 ≤ p a h j x)
    (budget : ∀ a ∈ U, ∀ h x, (∑ j, p a h j x) ≤ 1)
    (shrink : ∀ a ∈ U, ∀ h k, h ≤ k → S a k ⊆ S a h)
    (likely : ∀ a ∈ U, ∀ h, 1 ≤ (2 : ℝ)^L * avg (S a h) (p a h (w a h))) :
    U.card ≤ 2^(3 * Fintype.card I + 2 * (t*L)) := by
  have result := nested_lists I J A U t w S p (fun _ => L)
    unique past nonneg budget shrink likely
  simpa using result

end Direct.Repetition.Lists
