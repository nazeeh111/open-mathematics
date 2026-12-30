import StairPackets
import StairExact

/-! The largest number of grid occurrences in a record, by orientation. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Finset AxisChange

variable {d W a b : ℕ} {r : Run}

theorem capacity (ha : 0<a) (ab : a<b) (h : r.check W (d*b+a) a b=true) :
    r.times+(if r.turned then 1 else 0)≤d+1 := by
  obtain ⟨pos,rows,_⟩ := Run.form h
  have last : 0≤r.last := by unfold Run.last; omega
  have start := (Run.bounds_at h le_rfl last).2.1
  have endAt := (Run.bounds_at h last le_rfl).2.2.2.2
  rw [Run.top_val] at endAt
  simp only [Run.bottom,Form.eval,zero_mul,add_zero,Run.last,Nat.cast_add,Nat.cast_mul] at start endAt
  have high : (size b a r.turned:ℤ)≤r.high a b := by
    have z := Nat.le_mul_of_pos_left (size b a r.turned) rows
    unfold Run.high
    exact_mod_cast z
  have positive : (0:ℤ)<b := by omega
  have small : (a:ℤ)<b := by omega
  apply le_of_not_gt
  intro bad
  have debit : (d:ℤ)+2≤(r.times:ℤ)+(if r.turned then 1 else 0) := by
    cases t : r.turned <;> rw [t] at bad <;> simp only [Bool.false_eq_true,if_false,if_true] at bad ⊢ <;> omega
  have cost := mul_le_mul_of_nonneg_right debit positive.le
  cases t : r.turned <;> simp [size,t] at high cost <;>
    linarith only [high,cost,endAt,start,small,positive]

#print axioms capacity
end PalletLoading.Support.Sampling.Profile.Runs
