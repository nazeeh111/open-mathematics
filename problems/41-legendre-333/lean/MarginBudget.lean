import Legendre

/-! Energy above the smallest permitted absolute values at length 37. -/
namespace Legendre.MarginBudget
open Finset
set_option maxHeartbeats 4000000
abbrev N := ZMod 37
def count (z : ℤ) : ℤ := if z % 3 = 0 then 0 else 1
def cost (z : ℤ) : ℤ := z^2 - 9 + 8*count z
def size (x : N → ℤ) : ℤ := ∑ i, count (x i)
def extra (x : N → ℤ) : ℤ := ∑ i, cost (x i)

private theorem nonneg (z : ℤ) (h : z%2=1) : 0 ≤ cost z := by
  unfold cost count
  split_ifs with e
  · have a : 3 ≤ z ∨ z ≤ -3 := by omega
    rcases a with a | a
    · have t := mul_nonneg (show 0 ≤ z-3 by omega) (show 0 ≤ z+3 by omega)
      linarith
    · have t := mul_nonneg (show 0 ≤ -z-3 by omega) (show 0 ≤ -z+3 by omega)
      linarith
  · have a : 1 ≤ z ∨ z ≤ -1 := by omega
    rcases a with a | a
    · have t := mul_nonneg (show 0 ≤ z-1 by omega) (show 0 ≤ z+1 by omega)
      linarith
    · have t := mul_nonneg (show 0 ≤ -z-1 by omega) (show 0 ≤ -z+1 by omega)
      linarith

private theorem period (u t : ℤ) : cost (12*t+u) = 24*(6*t^2+t*u)+cost u := by
  have a : count (12*t+u) = count u := by
    unfold count
    split_ifs <;> omega
  unfold cost
  rw [a]
  ring

theorem divisible (z : ℤ) (h : z%2=1) : 24 ∣ cost z := by
  let u := z%12
  have a : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 := by unfold u; omega
  have b : 24 ∣ cost u := by
    rcases a with e|e|e|e|e|e <;> rw [e] <;> decide
  have c : 12*(z/12)+u = z := by unfold u; omega
  have d : 24 ∣ cost (12*(z/12)+u) := by
    rw [period]
    exact dvd_add (dvd_mul_right _ _) b
  rw [c] at d
  exact d

theorem ledger (x : N → ℤ) :
    extra x = corr x 0 - 333 + 8*size x := by
  unfold extra cost corr size
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp [N, pow_two]

theorem budget (x y : N → ℤ) (hx : ∀ i, x i % 2 = 1)
    (hy : ∀ i, y i % 2 = 1) (he : corr x 0 + corr y 0 = 650) :
    2 ≤ size x + size y ∧ (size x + size y) % 3 = 2 ∧
    extra x + extra y = 8*(size x + size y - 2) := by
  have a : 0 ≤ extra x := sum_nonneg fun i _ => nonneg _ (hx i)
  have b : 0 ≤ extra y := sum_nonneg fun i _ => nonneg _ (hy i)
  have c : 24 ∣ extra x := dvd_sum fun i _ => divisible _ (hx i)
  have d : 24 ∣ extra y := dvd_sum fun i _ => divisible _ (hy i)
  have f := ledger x
  have g := ledger y
  omega

end Legendre.MarginBudget
