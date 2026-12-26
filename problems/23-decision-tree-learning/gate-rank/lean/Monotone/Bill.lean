import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

/-! Multiplicative progress for positive integer weights. The weight at the
last step may drop to zero. No lower bound is needed on that final value. -/
namespace CubeTree.Bill

def drops (k : ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i < t, k*w (i+1) + w i ≤ k*w i

variable {k a b m t : ℕ} {w : ℕ → ℕ}

theorem one_chain_step (total core extra next : ℕ)
    (hit : total ≤ k*(core+extra))
    (charge : 2*next + max core extra ≤ 2*total) :
    4*k*next + total ≤ 4*k*total := by
  have h : core + extra ≤ 2 * max core extra := by omega
  have g := Nat.mul_le_mul_left k h
  have j := Nat.mul_le_mul_left k charge
  nlinarith

theorem two_lists {pos neg pos' neg' : ℕ}
    (down : pos' ≤ pos) (less : neg' ≤ neg)
    (step : k*pos' + pos ≤ k*pos ∨ k*neg' + neg ≤ k*neg) :
    k*(pos'*neg') + pos*neg ≤ k*(pos*neg) := by
  rcases step with h|h
  · have g := Nat.mul_le_mul_right neg h
    have l := Nat.mul_le_mul_left (k*pos') less
    nlinarith
  · have g := Nat.mul_le_mul_left pos h
    have l := Nat.mul_le_mul_right (k*neg') down
    nlinarith

theorem segment (steps : drops k w t) (hk : 0 < k) (ok : a+b ≤ t) :
    w (a+b) ≤ w a ∧ (k+b)*w (a+b) ≤ k*w a := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := steps (a+b) (by omega)
    obtain ⟨le,s⟩ := ih (by omega)
    have dec : w (a+b+1) ≤ w (a+b) :=
      Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) hk
    have aux := Nat.mul_le_mul_left b dec
    rw [Nat.add_succ]
    exact ⟨dec.trans le,by nlinarith⟩

theorem epochs (steps : drops k w t) (hk : 0 < k) (r : ℕ) (ok : r*k ≤ t) :
    2^r * w (r*k) ≤ w 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul] at ok ⊢
    have h := (segment steps hk ok).2
    have dec : 2*w (r*k+k) ≤ w (r*k) :=
      Nat.le_of_mul_le_mul_left (show k*(2*w (r*k+k)) ≤ k*w (r*k) by nlinarith) hk
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ dec).trans (ih (by omega))

theorem bill (steps : drops k w t) (hk : 0 < k) (r : ℕ) (hm : 0 < m)
    (start : w 0 ≤ 2^r*m) (live : ∀ i < t, m ≤ w i) :
    t ≤ (r+1)*k := by
  refine Nat.le_of_not_gt fun bad => ?_
  have e := epochs steps hk (r+1) bad.le
  have g := (Nat.mul_le_mul_left (2^(r+1)) (live _ bad)).trans (e.trans start)
  have p : 0 < 2^r*m := Nat.mul_pos (by exact Nat.pow_pos (by decide)) hm
  rw [pow_succ] at g
  nlinarith

end CubeTree.Bill
