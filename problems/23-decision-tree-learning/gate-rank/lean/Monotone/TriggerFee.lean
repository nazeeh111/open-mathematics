import Monotone.PriceScan

/-! The board, the physical cache and the tree are three different
objects. These inequalities are used only after fixing a path. -/
namespace CubeTree.TriggerFee
open Finset

/-- Rank along an arbitrary list of completed moves. Each recorded
decrease pays the error flag or the logical weight of this move. -/
theorem telescope (m : ℕ) (r pay : ℕ → ℕ)
    (step : ∀ i < m, pay i + r (i+1) ≤ r i) :
    (∑ j ∈ range m, pay j) + r m ≤ r 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i h => step i (by omega))
    have last := step m (by omega)
    rw [sum_range_succ]
    omega

/-- A strict bound at the last ordinary H request supplies one unit
of extra rank, independently of the answer actually taken. -/
theorem lastCost (R W flags remaining w : ℕ)
    (prefixPaid : W+flags+remaining ≤ R) (last : w+1 ≤ remaining) :
    W+w+1 ≤ R := by omega

theorem folded {Z A Q S J U M gap F : ℚ}
    (ordinary : Z ≤ A + F*M - J/2)
    (scans : S ≤ Q/2) (amount : Q = U+J)
    (nonneg : 0 ≤ F) (drops : M ≤ gap) :
    Z+S ≤ A + F*gap + U/2 := by
  linarith [mul_le_mul_of_nonneg_left drops nonneg]

theorem lowFee {c K a w s : ℚ} (price : a ≤ w)
    (paid : K ≤ c*a) (coarse : 0 ≤ c) (strong : c+1 ≤ s)
    (pos : 0 ≤ a) : K + a/2 ≤ s*w := by
  have h : 0 ≤ s := by linarith
  linarith [mul_le_mul_of_nonneg_left price h, mul_le_mul_of_nonneg_right strong pos]

theorem joined {R W q k K F s : ℚ} (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (balance : R = W+q) (gap : 1 ≤ q) (count : 0 ≤ k)
    (extra : 2 ≤ q ∨ 2 ≤ k)
    (cost : K ≤ 16*s*W-4*s*k) :
    K + F*q + F + 4 ≤ GuardFee.target s R 0 := by
  unfold GuardFee.target
  rw [balance]
  have h : 0 ≤ s := by linarith
  have b : 0 ≤ 16*s-F := by linarith
  rcases extra with many|many
  · linarith [mul_nonneg b (sub_nonneg.mpr many),mul_nonneg h count]
  linarith [mul_nonneg b (sub_nonneg.mpr gap), mul_nonneg h (sub_nonneg.mpr many)]

theorem loneCheap {w F s K : ℚ} (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (pos : 1 ≤ w) (cheap : K ≤ s*w) :
    K + F + F + 4 ≤ GuardFee.target s (w+1) 0 := by
  unfold GuardFee.target
  linarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr pos)]

theorem loneTagged {R a b F s K : ℚ} (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (rise : a+1 ≤ b) (child : K ≤ GuardFee.target s R a) :
    K + F + F + 4 ≤ GuardFee.target s R b := by
  unfold GuardFee.target at *
  linarith [mul_le_mul_of_nonneg_left rise (show 0 ≤ s by linarith)]

/-- The constant in the selection lemma can also include the initial
number of terms when every row carries an extra unit of price. -/
theorem extraUnit {B D R m W t n : ℚ} (unit : t ≤ W+n)
    (occ : W ≤ D*R) (many : n ≤ m) (cap : D*R+m ≤ B) : t ≤ B := by
  linarith

end CubeTree.TriggerFee
