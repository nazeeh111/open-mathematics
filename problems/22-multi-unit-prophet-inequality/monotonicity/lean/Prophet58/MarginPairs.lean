import Prophet58.MarginDimensions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! The actual finite set. A pair is indexed by rejections first
and selections second. The corresponding shorter horizon is m+k-1. -/
namespace Prophet58.Margin
open Finset

def pairs : Finset (Σ _m : ℕ, ℕ) :=
  (range (2^17)).sigma fun m =>
    if 13 ≤ m ∧ m < 125000 then Icc 5 (last m) else ∅

theorem mem_pairs {k m : ℕ} :
    (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ↔ rangeTest k m := by
  simp only [pairs,mem_sigma,mem_range,rangeTest,show (2:ℕ)^17 = 131072 by decide]
  split
  · rw [mem_Icc]
    omega
  · constructor
    · rintro ⟨_,h⟩
      simp at h
    · intro h
      omega

theorem subtotal_eq (n m : ℕ) :
    subtotal n m = ∑ i ∈ range (2^n), width (m*2^n+i) := by
  induction n generalizing m with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [subtotal,ih,ih,pow_succ,mul_two,sum_range_add]
    congr 1
    · refine sum_congr rfl (fun i _ => ?_)
      congr 1
      ring
    · refine sum_congr rfl (fun i _ => ?_)
      congr 1
      ring

theorem card_eq : pairs.card = subtotal 17 0 := by
  rw [pairs,card_sigma,subtotal_eq]
  refine sum_congr rfl (fun m _ => ?_)
  simp only [zero_mul,zero_add,width]
  split
  · rw [Nat.card_Icc]
    omega
  · exact card_empty

end Prophet58.Margin
