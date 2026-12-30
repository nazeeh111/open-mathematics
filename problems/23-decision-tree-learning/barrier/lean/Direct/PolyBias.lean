import Direct.PolyFlip
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Abs

/-! Average a Boolean function when each selector is set independently
with probability `x`. Conditioning on one bit preserves the range and adds
at most one to the degree, and adds nothing for an irrelevant bit. -/

open Finset Polynomial
namespace Direct.PolySign

variable {J : Type}

/-- Average over subsets of `s`, with all selectors outside `s` off. -/
private noncomputable def biasAverage (s : Finset J) (f : Finset J → ℝ) : Polynomial ℝ :=
  ∑ z ∈ s.powerset, C (f z) * X ^ z.card * (1 - X) ^ (s.card - z.card)

private theorem bias_empty (f : Finset J → ℝ) :
    biasAverage ∅ f = C (f ∅) := by
  simp [biasAverage]

private theorem bias_sum {T : Type} (s : Finset J) (t : Finset T)
    (f : T → Finset J → ℝ) :
    biasAverage s (fun z => ∑ a ∈ t, f a z) = ∑ a ∈ t, biasAverage s (f a) := by
  simp only [biasAverage, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

section

variable [DecidableEq J]

private theorem bias_insert {i : J} {s : Finset J} (hi : i ∉ s) (f : Finset J → ℝ) :
    biasAverage (insert i s) f =
      (1 - X) * biasAverage s f + X * biasAverage s (fun z => f (insert i z)) := by
  unfold biasAverage
  rw [sum_powerset_insert hi, card_insert_of_not_mem hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro z hz
    have h := card_le_card (mem_powerset.mp hz)
    rw [show s.card + 1 - z.card = s.card - z.card + 1 by omega, pow_succ]
    ac_rfl
  · apply sum_congr rfl
    intro z hz
    have h : i ∉ z := fun e => hi (mem_powerset.mp hz e)
    rw [card_insert_of_not_mem h, Nat.add_sub_add_right, pow_succ]
    ac_rfl

/-- Only relevant bits among the selectors being averaged can add degree. -/
private theorem bias_degree (s t : Finset J) (f : Finset J → ℝ)
    (free : ∀ i ∉ t, ∀ z, f (insert i z) = f z) :
    (biasAverage s f).natDegree ≤ (s ∩ t).card := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [bias_empty]
  | @insert i s hi ih =>
    rw [bias_insert hi]
    by_cases hit : i ∈ t
    · have dis : i ∉ s ∩ t := fun h => hi (mem_inter.mp h).1
      rw [insert_inter_of_mem hit, card_insert_of_not_mem dis, sub_mul, one_mul]
      have step (g : Finset J → ℝ) (hg : ∀ j ∉ t, ∀ z, g (insert j z) = g z) :
          (X * biasAverage s g).natDegree ≤ (s ∩ t).card + 1 := by
        apply natDegree_mul_le.trans
        rw [natDegree_X, Nat.add_comm]
        exact Nat.add_le_add_right (ih g hg) _
      apply natDegree_add_le_of_degree_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le ((ih f free).trans (Nat.le_succ _)) (step f free)
      · apply step
        intro j hj z
        rw [insert_comm, free j hj]
    · rw [insert_inter_of_not_mem hit, show (fun z => f (insert i z)) = f from
        funext (free i hit), ← add_mul, sub_add_cancel, one_mul]
      exact ih f free

private theorem bias_bound (s : Finset J) (f : Finset J → ℝ)
    {A : ℝ} (h : ∀ z, |f z| ≤ A) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(biasAverage s f).eval x| ≤ A := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa only [bias_empty, eval_C] using h ∅
  | @insert i s hi ih =>
    have ho : 0 ≤ 1 - x := sub_nonneg.mpr hx'
    rw [bias_insert hi, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ho, abs_of_nonneg hx]
    calc
      _ ≤ (1 - x) * A + x * A :=
        add_le_add (mul_le_mul_of_nonneg_left (ih f h) ho)
          (mul_le_mul_of_nonneg_left (ih (fun z => f (insert i z)) (fun z => h _)) hx)
      _ = A := by rw [← add_mul, sub_add_cancel, one_mul]

private theorem bias_constant (s : Finset J) (f : Finset J → ℝ) :
    (biasAverage s f).coeff 0 = f ∅ := by
  induction s using Finset.induction_on with
  | empty => rw [bias_empty, coeff_C_zero]
  | insert i s hi ih =>
    rw [bias_insert hi, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul_zero,
      coeff_X_mul_zero, sub_zero, add_zero, ih]

private theorem bias_linear (s : Finset J) (f : Finset J → ℝ) :
    (biasAverage s f).coeff 1 = ∑ j ∈ s, (f {j} - f ∅) := by
  induction s using Finset.induction_on with
  | empty => simp [bias_empty]
  | insert i s hi ih =>
    rw [bias_insert hi, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul _ 0,
      coeff_X_mul _ 0, bias_constant, bias_constant, ih, sum_insert hi,
      Finset.insert_empty, sub_eq_add_neg, sub_eq_add_neg (f {i})]
    ac_rfl

end

/-- The common-bias polynomial inherits the cube bound and degree.
Its slope at zero sums the changes from switching on one selector. -/
theorem bias_polynomial [Fintype J] [DecidableEq J] {D : ℕ} {h : (J → Bool) → ℝ}
    (hd : Direct.PolyFlip.DegreeLE D h) {A : ℝ} (hb : ∀ z, |h z| ≤ A) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ A) ∧
      p.coeff 1 = ∑ j, (h (fun k => decide (k = j)) - h (fun _ => false)) := by
  let word (z : Finset J) := fun k => decide (k ∈ z)
  refine ⟨biasAverage univ (fun z => h (word z)), ?_, ?_, ?_⟩
  · obtain ⟨T, t, q, heq, hs⟩ := hd
    simp only [heq]
    rw [bias_sum univ t (fun a z => q a (word z))]
    apply natDegree_sum_le_of_forall_le
    intro a ha
    obtain ⟨s, small, depends⟩ := hs a ha
    apply (bias_degree univ s _ ?_).trans ((card_le_card inter_subset_right).trans small)
    intro i hi z
    apply depends
    intro k hk
    have ne : k ≠ i := fun e => hi (e ▸ hk)
    simp [word, ne]
  · exact fun _ hx hx' => bias_bound _ _ (fun z => hb (word z)) hx hx'
  · simp [bias_linear, word]

end Direct.PolySign
