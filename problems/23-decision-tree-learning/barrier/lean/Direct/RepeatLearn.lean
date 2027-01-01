import Direct.RepeatOptimizeCap
import Direct.RepeatPruneFresh
import Direct.RepeatSample

/-!
# From example tuples to an explicit tree

Each ordered tuple of training words has the same probability under
independent uniform sampling. Two thirds of all tuples give a correct
answer. The label function, signs and witnessing tree do not occur in the
inputs to the learner. The proof covers the two tests of Section 2 and
uses the elementary concentration bound in RepeatSample. It does not
assert the smaller sample count for the rankings of Section 6.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Learn
open Cut

variable {I J : Type} [LinearOrder I] [Fintype I] [DecidableEq J] [Fintype J]
  {s r D m L : ℕ} {ε : ℚ}

/-- A successful draw. In particular, all copies count toward the size
of the ordinary output tree. The fraction is over a new uniform input. -/
def succeeds (f : Input I → Bool) (s D m L : ℕ) (ε : ℚ) (Q : J → Input I) : Prop :=
  let o := Optimize.boundedLearn Q (f ∘ Q) s D m L ε
  Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧
    ((univ.filter fun x => f x ≠ o.run x).card : ℚ) / Fintype.card (Input I) < ε

/-- Success for the tree returned on the same data used for all estimates.
No freshness, concentration or optimality assumption on the output. -/
theorem from_examples (J : Type) [DecidableEq J] [Fintype J] (f : Input I → Bool)
    (u : Unate.IsUnate f)
    (witness : ∃ t : DT I, t.run = f ∧ t.leaves ≤ s ∧ ∀ i, occurs i t ≤ r)
    (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (length : 128 * (D:ℚ)^2 ≤ ε * 2^L)
    (enough : 192 * (Fintype.card I + 1) * 2^(16*D) ≤ Fintype.card J) :
    2 * Fintype.card (J → Input I) ≤
      3 * (univ.filter (succeeds (J := J) f s D m L ε)).card := by
  obtain ⟨t, ht, sz, read⟩ := witness
  obtain ⟨v, fr, hv, vl, vo⟩ := Prune.fresh_representation t
  have eq := hv.trans ht
  have bound (i : I) := (vo i).trans (read i)
  rw [← eq] at u ⊢
  refine (Sample.uniform_estimates J v.run D enough).trans
    (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro Q good
  obtain ⟨_, mom, lab⟩ := mem_filter.mp good
  have out := Optimize.bounded_accuracy u fr (vl.trans sz) bound pos eps unit
    scale popular length mom lab
  exact mem_filter.mpr ⟨mem_univ _, out.2.2⟩

/-- The increasing case, with an explicit number of labeled examples. -/
theorem increasing (f : Input I → Bool) (up : Monotone f)
    (witness : ∃ t : DT I, t.run = f ∧ t.leaves ≤ s ∧ ∀ i, occurs i t ≤ r)
    (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (length : 128 * (D:ℚ)^2 ≤ ε * 2^L) :
    let N := 192 * (Fintype.card I + 1) * 2^(16*D)
    2 * Fintype.card (Fin N → Input I) ≤
      3 * (univ.filter (succeeds (J := Fin N) f s D m L ε)).card := by
  let N := 192 * (Fintype.card I + 1) * 2^(16*D)
  have enough : N ≤ Fintype.card (Fin N) := (Fintype.card_fin N).ge
  exact from_examples (Fin N) f (Unate.increasing up) witness pos eps unit scale
    popular length enough

end Direct.Repetition.Learn
