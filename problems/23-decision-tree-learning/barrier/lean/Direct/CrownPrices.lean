import Direct.CrownGain

/-! Log-free arithmetic for all paths with zero, multiple or sufficiently small expensive children. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def spent (l : List (Fb I × ℕ)) := (l.map Prod.snd).sum
def productV (l : List (Fb I × ℕ)) := (l.map (fun x => V x.1)).prod

def feasible (l : List (Fb I × ℕ)) :=
  ∀ p ∈ l, 2 ≤ V p.1 ∧ paid p.1 p.2

theorem discount (l : List (Fb I × ℕ)) (h : feasible l) :
    2^(spent l + 4*l.length) ≤ productV l ^ 9 := by
  induction l with
  | nil => simp [spent,productV]
  | cons p l ih =>
    obtain ⟨g,free⟩ := h _ List.mem_cons_self
    have head : (2:ℕ)^(p.2 + 4) ≤ V p.1 ^ 9 := by
      have q := (show 2^(p.2+6) ≤ bank p.1 from free).trans
        (maximum_bank p.1 (by omega))
      rw [show p.2+6 = 2+(p.2+4) by omega,pow_add] at q
      exact Nat.le_of_mul_le_mul_left q (by decide)
    have tail := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have count : spent (p::l) = p.2 + spent l := by simp [spent]
    have cost : productV (p::l) = V p.1 * productV l := by simp [productV]
    rw [count,List.length_cons,cost,mul_pow,
      show p.2+spent l+4*(l.length+1) = p.2+4+(spent l +4*l.length) by omega,pow_add]
    exact Nat.mul_le_mul head tail

theorem price_path {v p t k c : ℕ} (hv : 2 ≤ v) (price : 2^t * p ≤ 2*v)
    (fit : p ≤ v) (sum : 2^(k+4*c) ≤ p^9)
    (gap : (c = 0 ∧ p = 1) ∨ (c = 1 ∧ 2*p ≤ v) ∨ 2 ≤ c) :
    (2:ℕ)^(k+t+1+6) ≤ v^9 := by
  have raw : 2^(k+t+1+6) * 2^(4*c) ≤ (2^8 * p^8)*v := by
    calc
      _ = (2^7 * (2:ℕ)^t) * 2^(k+4*c) := by
        rw [← pow_add,← pow_add,← pow_add];congr 1;omega
      _ ≤ (2^7 * 2^t) * p^9 := Nat.mul_le_mul_left _ sum
      _ = (2^7 * p^8)*(2^t*p) := by ring
      _ ≤ (2^7 * p^8)*(2*v) := Nat.mul_le_mul_left _ price
      _ = (2^8 * p^8)*v := by ring
  have le : 2^8 * p^8 ≤ v^8 * 2^(4*c) := by
    rcases gap with ⟨_,rfl⟩|⟨_,a⟩|a
    · rw [one_pow,mul_one]
      exact (Nat.pow_le_pow_left hv 8).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
    · rw [← mul_pow]
      exact (Nat.pow_le_pow_left a 8).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left fit _)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have q := raw.trans (Nat.mul_le_mul_right v le)
  rw [mul_right_comm (v^8),← pow_succ] at q
  exact Nat.le_of_mul_le_mul_right q (pow_pos (by decide) _)

end Direct.Crown
