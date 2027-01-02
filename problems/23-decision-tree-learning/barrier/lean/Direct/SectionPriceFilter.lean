import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Count

/-!
# Filtering candidates by frequency in a deterministic sample

The multiset of trials can repeat a seed. Each seed contributes one vote per
distinct candidate it outputs. The final bound depends only on the individual
list bound and the required fraction of trials.
-/

open Finset
namespace Direct.Section.Price

variable {τ A : Type*} [DecidableEq A]

/-- Multiplicity is taken from the seed sample, never from a single output list. -/
def votes (T : Multiset τ) (L : τ → Finset A) (x : A) : ℕ :=
  T.countP fun t => x ∈ L t

variable {T : Multiset τ} {L : τ → Finset A} {C p a d : ℕ}

/-- Count incidences in any test set of candidates. The scale `p` allows
single-trial bounds with a denominator. -/
theorem votes_bound (U : Finset A) (cap : ∀ t ∈ T, (L t).card * p ≤ C) :
    (∑ x ∈ U, votes T L x) * p ≤ T.card * C := by
  induction T using Multiset.induction_on with
  | empty => simp [votes]
  | cons t T ih =>
    have ct := cap t (Multiset.mem_cons_self t T)
    have rest := ih fun s hs => cap s (Multiset.mem_cons_of_mem hs)
    have h : (∑ x ∈ U, if x ∈ L t then 1 else 0) ≤ (L t).card := by
      rw [sum_ite_mem U (L t) (fun _ => 1), sum_const, Nat.nsmul_eq_mul, mul_one]
      exact card_le_card inter_subset_right
    simp only [votes, Multiset.countP_cons, sum_add_distrib, Multiset.card_cons]
    rw [Nat.add_mul, Nat.add_mul T.card, one_mul]
    exact Nat.add_le_add rest ((Nat.mul_le_mul_right p h).trans ct)

variable [DecidableEq τ]

/-- Keep names found on at least a fraction `a/d` of the trials. A name
outside the union need never be inspected. -/
def frequent (T : Multiset τ) (L : τ → Finset A) (a d : ℕ) : Finset A :=
  (T.toFinset.biUnion L).filter fun x => T.card * a ≤ votes T L x * d

theorem mem_frequent {x : A} (nonempty : 0 < T.card) (positive : 0 < a) :
    x ∈ frequent T L a d ↔ T.card * a ≤ votes T L x * d := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hv : 0 < votes T L x := by
    by_contra bad
    rw [Nat.eq_zero_of_not_pos bad, zero_mul] at h
    exact Nat.not_le_of_lt (Nat.mul_pos nonempty positive) h
  obtain ⟨t, ht, hx⟩ := Multiset.countP_pos.mp hv
  exact mem_biUnion.mpr ⟨t, Multiset.mem_toFinset.mpr ht, hx⟩

/-- For lists of length at most `C/p` per trial, at most `C d/(p a)` names
survive. The sample size cancels exactly. -/
theorem frequent_scaled_bound (nonempty : 0 < T.card)
    (cap : ∀ t ∈ T, (L t).card * p ≤ C) (a d : ℕ) :
    (frequent T L a d).card * a * p ≤ C * d := by
  let U := frequent T L a d
  have h : U.card * (T.card * a) ≤ (∑ x ∈ U, votes T L x) * d := by
    rw [sum_mul, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  apply Nat.le_of_mul_le_mul_left _ nonempty
  calc
    _ = U.card * (T.card * a) * p := by rw [← Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (∑ x ∈ U, votes T L x) * d * p := Nat.mul_le_mul_right _ h
    _ = (∑ x ∈ U, votes T L x) * p * d := Nat.mul_right_comm _ _ _
    _ ≤ T.card * C * d := Nat.mul_le_mul_right _ (votes_bound U cap)
    _ = _ := Nat.mul_assoc _ _ _

theorem frequent_bound (nonempty : 0 < T.card)
    (cap : ∀ t ∈ T, (L t).card ≤ C) (a d : ℕ) :
    (frequent T L a d).card * a ≤ C * d := by
  have scaled : ∀ t ∈ T, (L t).card * 1 ≤ C := by simpa only [mul_one] using cap
  simpa only [mul_one] using frequent_scaled_bound nonempty scaled a d

end Direct.Section.Price
