import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Boolean cube embedded in a polynomial ring of characteristic two.
The two identities needed to count independent moment equations. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

/-- A point of the cube, represented by the indices of its ones. -/
abbrev Point (n : ℕ) := Finset (Fin n)

abbrev R := Polynomial (ZMod 2)
open Polynomial

variable {n b h d m : ℕ}

/-- An injective encoding by a polynomial over the two-element field. -/
def tag (x : Point n) : R := ∑ i ∈ x, X ^ i.val

theorem tag_coeff (x : Point n) (i : Fin n) :
    (tag x).coeff i.val = if i ∈ x then 1 else 0 := by
  rw [tag, finset_sum_coeff]
  simp [coeff_X_pow, Fin.val_inj]

theorem tag_injective : Function.Injective (tag (n := n)) := by
  intro x y e
  ext i
  have q := congrArg (fun f : R => f.coeff i.val) e
  change (tag x).coeff i.val = (tag y).coeff i.val at q
  rw [tag_coeff, tag_coeff] at q
  split_ifs at q <;> simp_all

theorem powers_injective {b : ℕ} :
    Function.Injective (fun i : Fin b => (X : R) ^ (2 ^ i.val)) := by
  intro i j h
  have s := congrArg (fun f : R => f.coeff (2 ^ i.val)) h
  simp only [coeff_X_pow, if_true] at s
  have key : 2 ^ j.val = (2:ℕ) ^ i.val := by
    by_contra h'
    simp [h',Ne.symm h'] at s
  exact Fin.ext ((Nat.pow_right_injective (by decide : 1 < 2)) key.symm)

/-- Powers with a single binary digit are linear in the bits. -/
theorem fresh (x : Point n) (j : ℕ) :
    tag x ^ (2 ^ j) = ∑ i ∈ x, ((X : R) ^ (2 ^ j)) ^ i.val := by
  rw [tag, sum_pow_char_pow 2 j]
  apply sum_congr rfl
  intro i _
  rw [←pow_mul, ←pow_mul, Nat.mul_comm]

/-- Each positive exponent h uses a block of b bits. -/
def bits (h : ℕ) := Nat.log 2 h + 1

theorem bits_bounds (pos : 0 < h) :
    2^(bits h-1) ≤ h ∧ h < 2^bits h := by
  exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt pos), Nat.lt_pow_succ_log_self (by decide : 1 < 2) h⟩

theorem fits (pos : 0 < h) (lt : h < 2^n) : bits h ≤ n := by
  have hp := (bits_bounds pos).1
  by_contra! e
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ bits h - 1 by omega)
  omega

/-- Removing the highest bit after adding a lower single-bit power
strictly reduces the original exponent, including when a carry occurs. -/
theorem carry (pos : 0 < h) {j : ℕ} (small : j < bits h) :
    ∃ a r : ℕ, a < h ∧ h + 2^j = a + 2^r := by
  have ⟨lo,hi⟩ := bits_bounds pos
  by_cases c : 2^bits h ≤ h + 2^j
  · have p := Nat.pow_lt_pow_right (by decide : 1 < 2) small
    exact ⟨h+2^j-2^bits h,bits h,by omega,by omega⟩
  · have k : 2^bits h = 2^(bits h-1)*2 := by
      simp [bits, pow_succ]
    have jlt : j < bits h-1 := by
      by_contra! e
      have z := Nat.pow_le_pow_right (by decide : 0 < 2) e
      omega
    have p := Nat.pow_lt_pow_right (by decide : 1 < 2) jlt
    exact ⟨h+2^j-2^(bits h-1),bits h-1,by omega,
      (Nat.sub_add_cancel (lo.trans (Nat.le_add_right h (2^j)))).symm⟩

end Direct.First
