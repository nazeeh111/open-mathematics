import Mathlib.Algebra.BigOperators.Intervals
import Separation

/-! The coefficient recurrence with equal positive and negative sums.
In the Gram application u_i and v_i are the Laurent coefficients in
degrees i+1 and -(i+1) of the outer variable. -/
namespace DyadicTail
open ProductSeparation
variable {V : Type*} [AddCommGroup V]
set_option maxHeartbeats 600000

theorem from_sums {u v : ℕ → V} {a b : ℕ}
    (pos : 0<a) (eq : ∑ i ∈ Finset.range a, u i = ∑ i ∈ Finset.range b, v i) :
    separates u v := by
  intro f su sv
  have h := congrArg f eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [Finset.sum_range_succ',map_add,map_sum,map_sum] at h
  simpa only [su,sv,Finset.sum_const_zero,zero_add] using h

theorem no_alias {A B : V →+ V} (sum : ∀ x, A x+B x=x)
    (u v : ℕ → V) (forward : ∀ i, A (u i) = B (u (i+1)))
    (backward : ∀ i, B (v i) = A (v (i+1)))
    (a b : ℕ) (finite_u : ∀ i, a ≤ i → u i = 0)
    (finite_v : ∀ i, b ≤ i → v i = 0)
    (equal : ∑ i ∈ Finset.range a, u i = ∑ i ∈ Finset.range b, v i) :
    (∀ i, u i=0) ∧ (∀ i, v i=0) := by
  refine two_sided sum u v forward backward a b finite_u finite_v ?_ ?_
  · by_cases d : 0<a
    · exact from_sums d equal
    · intro f _ _
      rw [finite_u 0 (by omega),map_zero]
  · by_cases d : 0<b
    · exact from_sums d equal.symm
    · intro f _ _
      rw [finite_v 0 (by omega),map_zero]

#print axioms no_alias
end DyadicTail
