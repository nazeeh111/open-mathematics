import Prophet58.SkewCount

/-! The finite set remaining after removing all capacities at least 1500. -/
namespace Prophet58.Lag
open Finset
open Skew (low high ceilingM slice remaining mem_slice card_slice)
attribute [local irreducible] Dilation.budget

def width (k : ℕ) :=
  if 5 ≤ k ∧ k ≤ 1499 then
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

def window : Finset (Σ _k : ℕ, ℕ) :=
  (range (2^11)).sigma fun k => if 5 ≤ k ∧ k ≤ 1499 then slice k else ∅

attribute [local irreducible] window
theorem mem_window {k m : ℕ} : (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ window ↔
    remaining k m ∧ k < 1500 := by
  rw [window,mem_sigma,mem_range,show (2:ℕ)^11=2048 by decide]
  split
  next g =>
    change 5 ≤ k ∧ k ≤ 1499 at g
    rw [mem_slice g.1]
    simp only [show k < 2048 by omega,show k < 1500 by omega,true_and,and_true]
  next g =>
    change ¬ (5 ≤ k ∧ k ≤ 1499) at g
    constructor
    · intro h
      simp at h
    intro h
    exact (g ⟨h.1.2.2.1,by omega⟩).elim

theorem card_eq : window.card = subtotal 11 0 := by
  rw [window,card_sigma,subtotal_eq]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [zero_mul,zero_add,width]
  split
  · exact card_slice k
  · exact card_empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem total_count : subtotal 11 0 = 11321285 := by decide +kernel

theorem card_window : window.card = 11321285 := card_eq.trans total_count

attribute [local irreducible] Skew.residual
set_option maxRecDepth 6000
theorem subset : window ⊆ Skew.residual := by
  rintro ⟨k,m⟩ h
  exact Skew.mem_residual.mpr (mem_window.mp h).1

theorem removed : (Skew.residual \ window).card = 1422253 := by
  rw [Finset.card_sdiff subset,Skew.card_residual,card_window]

end Prophet58.Lag
