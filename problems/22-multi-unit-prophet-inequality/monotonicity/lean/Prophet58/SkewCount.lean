import Prophet58.SkewDomain

/-! The interval count uses thirteen binary levels. Zero lengths
beyond the maximum capacity are retained in the calculation. -/
namespace Prophet58.Skew
open Finset
attribute [local irreducible] Dilation.budget

def width (k : ℕ) :=
  if 5 ≤ k ∧ k ≤ 5623 then
    (min 56 (ceilingM k)+1-low k) + (ceilingM k+1-high k)
  else 0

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

def residual : Finset (Σ _k : ℕ, ℕ) :=
  (range (2^13)).sigma fun k => if 5 ≤ k ∧ k ≤ 5623 then slice k else ∅

attribute [local irreducible] residual
theorem mem_residual {k m : ℕ} : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ residual ↔ remaining k m := by
  rw [residual,mem_sigma,mem_range,show (2:ℕ)^13=8192 by decide]
  split
  next g =>
    rw [mem_slice g.1]
    exact and_iff_right (by omega)
  next g =>
    constructor
    · intro h
      simp at h
    intro h
    exact (g ⟨h.2.2.1,(limits h).1⟩).elim

theorem card_slice (k : ℕ) :
    (slice k).card = (min 56 (ceilingM k)+1-low k) + (ceilingM k+1-high k) := by
  have h : Disjoint (firstPart k) (secondPart k) := by
    rw [disjoint_left]
    intro m a b
    rw [firstPart,mem_Icc] at a
    rw [secondPart,mem_Icc,high] at b
    omega
  rw [slice,card_union_of_disjoint h,firstPart,secondPart,Nat.card_Icc,Nat.card_Icc]

theorem card_eq : residual.card = subtotal 13 0 := by
  rw [residual,card_sigma,subtotal_eq]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [zero_mul,zero_add,width]
  split
  · exact card_slice k
  · exact card_empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem total_count : subtotal 13 0 = 12743538 := by decide +kernel

theorem card_residual : residual.card = 12743538 := card_eq.trans total_count

end Prophet58.Skew
