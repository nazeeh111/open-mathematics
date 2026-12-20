import Direct.ExplainFill

/-! An exact integer block bound for greedy elimination. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short

/-- One favorable answer kills at least a 7/(8k) fraction. The
multiplicative form avoids division, including empty survivor sets. -/
def shrink (k : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i, 8*k*x (i+1) + 7*x i ≤ 8*k*x i

/-- Two terms beyond the constant in the reciprocal estimate suffice
to prove halving in a block. -/
theorem block {k : ℕ} {x : ℕ → ℕ} (pos : 0 < k) (rate : shrink k x) :
    2*x k ≤ x 0 := by
  have step (j : ℕ) (hj : j < k) :
      8*k*x (k-(j+1)) ≥ (8*k+7)*x (k-j) := by
    have s := rate (k-(j+1))
    rw [show k-(j+1)+1 = k-j by omega] at s
    have le : x (k-j) ≤ x (k-(j+1)) :=
      Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans s) (by omega)
    linarith only [le,s]
  have key (j : ℕ) (hj : j ≤ k) :
      (128*k^2 + 112*k*j + 49*j*(j-1))*x k ≤ 128*k^2*x (k-j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have z := step j (by omega)
      have v := ih (by omega)
      have a := Nat.mul_le_mul_left (8*k+7) v
      have b := Nat.mul_le_mul_left (128*k^2) z
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*k by omega)
      rw [Nat.add_sub_cancel]
      cases j with
      | zero => simp only [Nat.zero_sub] at a; linarith only [a,b]
      | succ j =>
        simp only [Nat.add_sub_cancel,Nat.succ_sub_one] at a ⊢
        linarith only [a,b,show 0 ≤ j^2*x k by omega,show 0 ≤ j*x k by omega]
  by_cases h : k = 1
  · subst k
    have s := rate 0
    norm_num at s
    omega
  have large : 2 ≤ k := by omega
  have p := key k le_rfl
  rw [Nat.sub_self] at p
  have f : 2*(128*k^2) ≤ 128*k^2 + 112*k*k + 49*k*(k-1) := by
    have a := Nat.mul_le_mul_left k (show 16*k ≤ 49*(k-1) by omega)
    linarith only [a]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128*k^2 by positivity)
  rw [← mul_assoc,mul_comm _ 2]
  exact (Nat.mul_le_mul_right _ f).trans p

theorem clear_blocks {k b : ℕ} {x : ℕ → ℕ}
    (pos : 0 < k) (rate : shrink k x) (initial : x 0 < 2^b) :
    x (k*b) = 0 := by
  have h (n : ℕ) : 2^n * x (k*n) ≤ x 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have r : shrink k (fun i => x (k*n+i)) := fun i => by
        simpa only [Nat.add_assoc] using rate (k*n+i)
      have e : 2*x (k*(n+1)) ≤ x (k*n) := by
        simpa [Nat.mul_succ] using block pos r
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ e).trans ih
  by_contra ne
  exact (not_le_of_gt initial) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne)).trans (h b))

end Short

end Direct.Explain
