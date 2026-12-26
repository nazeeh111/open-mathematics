import Direct.TollTrace

/-! Rounding the initial weight and the virtual charges to a scale and an integer cost. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {v d w n k r : ℕ}

theorem pow_exists (n : ℕ) : ∃ m, n ≤ 2^(m : ℕ) := by
  refine ⟨n,?_⟩
  induction n with
  | zero => decide
  | succ n h =>
    rw [pow_succ]
    have p := pow_pos (by decide : (0 : ℕ) < 2) n
    omega

def binary (v : ℕ) := Nat.find (pow_exists v)
theorem binary_up (n : ℕ) : n ≤ 2^binary n := Nat.find_spec (pow_exists n)
theorem binary_le (p : n ≤ 2^r) : binary n ≤ r := Nat.find_min' (pow_exists n) p

theorem binary_pos (p : 2 ≤ v) : 1 ≤ binary v := by
  have h := binary_up v
  by_contra e
  rw [show binary v = 0 by omega,pow_zero] at h
  omega

theorem binary_limit (p : 2 ≤ v) : 2^binary v ≤ 2*v := by
  have b := binary_pos p
  have m : v > 2^(binary v - 1) := by
    by_contra bad
    have n := binary_le (le_of_not_gt bad)
    omega
  have h : binary v = binary v - 1 + 1 := by omega
  calc
    _ = 2^(binary v - 1 + 1) := congrArg (fun n => 2^n) h
    _ ≤ _ := by rw [pow_succ];omega

def allot (k : ℕ) := 2*k * (22+binary k)
def limit (k w : ℕ) := 2*k * (binary w+1)
def rounds (k w : ℕ) := (limit k w + allot k - 1) / allot k

theorem allot_pos (a : 0 < k) : 0 < allot k :=
  Nat.mul_pos (by omega) (by omega)

theorem rounds_up (a : 0 < k) : limit k w ≤ allot k * rounds k w := by
  have h := Nat.div_add_mod (limit k w + allot k - 1) (allot k)
  have u := Nat.mod_lt (limit k w + allot k - 1) (allot_pos a)
  unfold rounds
  omega

theorem limit_from (n : w ≤ k*v*(2*v)^9) :
    binary w ≤ binary k + binary v + (binary v+1)*9 := by
  apply binary_le
  calc
    w ≤ _ := n
    _ ≤ (2^binary k)*(2^binary v)*(2*(2^binary v))^9 :=
      Nat.mul_le_mul (Nat.mul_le_mul (binary_up _) (binary_up _))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (binary_up _)) 9)
    _ = _ := by rw [pow_add,pow_add,pow_mul,pow_succ (2:ℕ) (binary v), Nat.mul_comm 2 (2^binary v)]

theorem rounds_le (a : 0 < k) (p : 2 ≤ v) (n : w ≤ k*v*(2*v)^9) :
    rounds k w ≤ binary v := by
  have h := limit_from n
  have one := binary_pos p
  have r := Nat.le_mul_of_pos_right (binary k) one
  have capacity : limit k w ≤ allot k * binary v := by
    rw [limit,allot,Nat.mul_assoc (2*k) _ _,Nat.add_mul]
    apply Nat.mul_le_mul_left
    omega
  apply (Nat.div_le_iff_le_mul (allot_pos a)).mpr
  rw [Nat.mul_comm (binary v)]
  omega

end Direct.Toll
