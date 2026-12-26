import Prophet58.DilationBudget
import Prophet58.MarginPairs

/-! Count only the pairs discharged by the rescaled tables.
Enumeration in the selection coordinate takes 4096 summands,
including the zero terms beyond the last band. -/
namespace Prophet58.Dilation
open Finset

def upperM (k : ℕ) := if k ≤ 2500 then 124999 else min 124999 ((2500*k-1)/(k-2500))

def width (k : ℕ) :=
  if 5 ≤ k ∧ k ≤ 2616 then upperM k + 1 - budget k else 0

def subtotal : ℕ → ℕ → ℕ
  | 0, k => width k
  | i+1, k => subtotal i (2*k) + subtotal i (2*k+1)

theorem subtotal_eq (n k : ℕ) :
    subtotal n k = ∑ i ∈ range (2^n), width (k*2^n+i) := by
  induction n generalizing k with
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

def cut : Finset (Σ _k : ℕ, ℕ) :=
  (range (2^12)).sigma fun k =>
    if 5 ≤ k ∧ k ≤ 2616 then Icc (budget k) (upperM k) else ∅

theorem card_eq : cut.card = subtotal 12 0 := by
  rw [cut,card_sigma,subtotal_eq]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [zero_mul,zero_add,width]
  split
  · rw [Nat.card_Icc]
  · exact card_empty

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem total : subtotal 12 0 = 228572088 := by decide +kernel

theorem card_cut : cut.card = 228572088 := card_eq.trans total

end Prophet58.Dilation
