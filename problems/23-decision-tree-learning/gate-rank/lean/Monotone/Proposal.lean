import Monotone.RankBudget

/-! Uniform error over the physical partition, and a work bound
for proposals with independent searches at each possible reply. -/
namespace CubeTree.Proposal
open Finset

variable {I : Type}

theorem uniform (S : Finset I) (p measured truth : I → ℚ) (e : ℚ)
    (positive : ∀ i ∈ S, 0 ≤ p i) (total : ∑ i ∈ S, p i = 1)
    (accurate : ∀ i ∈ S, truth i ≤ measured i + e) :
    (∑ i ∈ S, p i * truth i) ≤ (∑ i ∈ S, p i * measured i) + e := by
  calc
    _ ≤ ∑ i ∈ S, p i * (measured i + e) := sum_le_sum fun i hi =>
       mul_le_mul_of_nonneg_left (accurate i hi) (positive i hi)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul]

theorem chooseTree (p good m best e : ℚ)
    (compare : m ≤ best) (selected : p ≤ m+e/2)
    (available : best ≤ good+e/2) : p ≤ good+e := by linarith

theorem failures (j : ℕ) (pos : 1 ≤ j) :
    18*2^j ≤ 6^(j+1) := by
  induction j,pos using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ 2, pow_succ 6 (j+1)]
    omega

theorem square (j : ℕ) : (j+1)^2 ≤ 4^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    exact le_trans (show (j+1+1)^2 ≤ ((j+1)*2)^2 from
      Nat.pow_le_pow_left (by omega) 2)
      (by rw [mul_pow]; omega)

theorem factor (i : ℕ) :
    6*(i+1)^2*2^(i+1) ≤ 12*8^i := by
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (square i)))
  rw [pow_succ,show (8:ℕ) = 4*2 by decide,mul_pow]
  exact le_of_eq (by ring)

def slots (b : ℕ) : ℕ := ∑ i ∈ range b, 12*8^i * 32^(b-(i+1))

theorem slotsFormula (b : ℕ) : 2*slots b + 8^b = 32^b := by
  induction b with
  | zero => simp [slots]
  | succ b ih =>
    have step : slots (b+1) = 32*slots b + 12*8^b := by
      unfold slots
      rw [sum_range_succ, Nat.sub_self,pow_zero,mul_one,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show b+1-(i+1) = b-(i+1)+1 by omega, pow_succ]
      ring
    rw [step,pow_succ,pow_succ]
    omega

/-- All proposals may fail. The search is bounded even then. -/
theorem work (T : ℕ → ℕ) (base : T 0 ≤ 1)
    (grow : ∀ b, 0 < b → T b ≤ 1 +
      ∑ i ∈ range b, 6*(i+1)^2*2^(i+1)*T (b-(i+1))) (b : ℕ) :
    T b ≤ 32^b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      simpa using base
    have e : 0 < 8^b := Nat.pow_pos (by decide)
    refine le_trans (grow b (by omega)) (le_trans (Nat.add_le_add_left ?_ 1)
      (show 1 + slots b ≤ 32^b by have hh := slotsFormula b; omega))
    unfold slots
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul (factor i) (ih _ (by omega))

end CubeTree.Proposal
