import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite parts of the fixed-order lower bound. A cell is a state at a cut
together with a suffix. Inside it the two conditional prefixes have the
same probability of producing a win. The entropy estimate and the
existence of the regular graph are external to these statements.
-/

namespace CubeTree.Width

open Finset

theorem risk {α : Type*} (s : Finset α) (w p : α → ℚ)
    (weight : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (p i - (p i)^2)) ≤
        ∑ i ∈ s, w i * min (p i) (1 - p i) := by
  refine sum_le_sum ?_
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (weight i hi)
  exact le_min (by nlinarith [sq_nonneg (p i)]) (by nlinarith [sq_nonneg (1 - p i)])

theorem second {α : Type*} (s : Finset α) (w p : α → ℚ) (v : ℚ)
    (unit : (∑ i ∈ s, w i) = 1) (mean : (∑ i ∈ s, w i*p i) = v) :
    (∑ i ∈ s, w i * (p i)^2) = v^2 + ∑ i ∈ s, w i * (p i-v)^2 := by
  have identity : (∑ i ∈ s, w i*(p i-v)^2) =
      ∑ i ∈ s, (w i*(p i)^2 - (w i*p i)*(2*v) + w i*v^2) := by
    exact sum_congr rfl (fun i _ => by ring)
  rw [identity, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, mean, unit]
  ring

theorem repeated {α : Type*} (s : Finset α) (p q r : α → ℚ)
    {a b info : ℚ} (p0 : ∀ i ∈ s, 0 ≤ p i) (q0 : ∀ i ∈ s, 0 ≤ q i)
    (r0 : ∀ i ∈ s, 0 ≤ r i) (pa : ∀ i ∈ s, p i ≤ a)
    (qb : ∀ i ∈ s, q i ≤ b) (b0 : 0 ≤ b) (cap : (∑ i ∈ s, r i) ≤ info) :
    (∑ i ∈ s, q i*((p i)^2+r i)) ≤ a*(∑ i ∈ s, q i*p i)+b*info := by
  calc
    _ ≤ ∑ i ∈ s, (a*(q i*p i)+b*r i) := by
      refine sum_le_sum ?_
      intro i hi
      have u := mul_le_mul_of_nonneg_right (pa i hi) (mul_nonneg (q0 i hi) (p0 i hi))
      have v := mul_le_mul_of_nonneg_right (qb i hi) (r0 i hi)
      nlinarith only [u,v]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cap b0)

theorem cut {all smallL smallR largePair : ℕ}
    (count : all ≤ smallL + smallR + largePair)
    (left : 4 * smallL ≤ all) (right : 4 * smallR ≤ all) :
    all ≤ 2 * largePair := by omega

theorem contradiction {nu p q mass widthCost joint marginal risk total : ℚ}
    (pos : 0 < nu) (tiny : nu ≤ 1/64)
    (early : p ≤ 1/16) (late : q ≤ 1/16)
    (states : widthCost ≤ nu/2)
    (hit : nu - nu^2/2 ≤ marginal)
    (both : joint ≤ nu*p + widthCost + nu^2 + nu*q)
    (coupled : marginal - joint ≤ risk)
    (pinned : 1/16 ≤ mass)
    (transfer : mass * risk ≤ total) :
    nu/64 < total := by
  have base : nu/4 < risk := by
    nlinarith only [states, hit, both, coupled, pos,
      mul_le_mul_of_nonneg_left tiny pos.le,
      mul_le_mul_of_nonneg_left early pos.le,
      mul_le_mul_of_nonneg_left late pos.le]
  nlinarith only [base, pos, transfer, mul_le_mul_of_nonneg_right pinned
    (show 0 ≤ risk by linarith)]

end CubeTree.Width
