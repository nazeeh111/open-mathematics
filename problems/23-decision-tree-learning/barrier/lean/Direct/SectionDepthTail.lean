import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Short binomial sums

The rank bound can be deduced from a minimum leaf count. The elementary
power estimate below gives an explicit linear rate without asymptotics.
For a rule on at most `b` positions with minimum leaf count `L` and
rank `r`, the inequalities `L^d ≥ 2^b` and `4*d ≤ 2^u` imply
`b ≤ u * r * (2*d)`.
-/

open Finset
namespace Direct.Section.Depth

/-- The partial binomial sum up to and including rank `r`. -/
def capacity (b r : ℕ) := ∑ j ∈ range (r+1), b.choose j

theorem capacity_step (b r : ℕ) :
    capacity (b+1) (r+1) = capacity b r + capacity b (r+1) := by
  unfold capacity
  rw [sum_range_succ', sum_range_succ' (fun j => b.choose j) (r+1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right, Nat.add_assoc]

theorem capacity_pos (b r : ℕ) : 1 ≤ capacity b r := by
  unfold capacity
  rw [sum_range_succ', Nat.choose_zero_right]
  exact Nat.le_add_left ..

/-- Evaluate the generating polynomial with a discount of `1/a` per
unit of rank. Multiplying through keeps the bound integral. -/
theorem capacity_power (b r a : ℕ) (ha : 0 < a) :
    a^b * capacity b r ≤ (a+1)^b * a^r := by
  induction b generalizing r with
  | zero =>
    have e : capacity 0 r = 1 := by
      rw [capacity, sum_range_succ']
      simp
    simpa [e] using (Nat.one_le_pow r a ha)
  | succ b ih =>
    cases r with
    | zero => simpa [capacity] using Nat.pow_le_pow_left (Nat.le_succ a) (b+1)
    | succ r =>
      rw [capacity_step, pow_succ a b]
      calc
        _ = a * (a^b * capacity b r + a^b * capacity b (r+1)) := by ring
        _ ≤ a * ((a+1)^b * a^r + (a+1)^b * a^(r+1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (ih r) (ih (r+1)))
        _ = _ := by ring

private theorem power_ratio (a h : ℕ) (small : 2*h ≤ a) : (a+1)^h ≤ 2 * a^h := by
  have step (m : ℕ) (le : m ≤ a) : (a+1)^m * (a+1-m) ≤ a^m * (a+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (a+1)*(a+1-(m+1)) ≤ (a+1-m)*a := by
        rw [show a+1-(m+1) = a-m by omega, show a+1-m = a-m+1 by omega,
          Nat.add_mul, Nat.add_mul, one_mul, one_mul, Nat.mul_comm a]
        exact Nat.add_le_add_left (Nat.sub_le _ _) _
      rw [pow_succ, pow_succ, Nat.mul_assoc]
      calc
        _ ≤ (a+1)^m * ((a+1-m)*a) := Nat.mul_le_mul_left _ e
        _ = ((a+1)^m * (a+1-m)) * a := by ring
        _ ≤ (a^m * (a+1)) * a := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+1-h by omega)
  calc
    _ ≤ a^h * (a+1) := step h (by omega)
    _ ≤ a^h * (2*(a+1-h)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem capacity_rate {b r d u : ℕ} (scale : 4*d ≤ 2^u) (small : u*r*(2*d) < b) :
    capacity b r ^ d < 2^b := by
  let a := 2^u
  let h := 2*d
  have pos : 0 < a := Nat.pow_pos (by decide)
  have ratio : (a+1)^h ≤ 2*a^h := power_ratio _ _ (by unfold a h; omega)
  have cap : capacity b r ^ h ≤ 2^b * (a^r)^h := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos : 0 < a^(b*h))
    calc
      _ = (a^b * capacity b r)^h := by rw [mul_pow, pow_mul]
      _ ≤ ((a+1)^b * a^r)^h := Nat.pow_le_pow_left (capacity_power _ _ _ pos) _
      _ = ((a+1)^h)^b * (a^r)^h := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm b h, pow_mul]
      _ ≤ (2*a^h)^b * (a^r)^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratio b)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm h b]; ring
  by_contra! large
  have lower : 2^(b*2) ≤ capacity b r ^ h := by
    rw [pow_mul, show h = d*2 from Nat.mul_comm .., pow_mul]
    exact Nat.pow_le_pow_left large 2
  have upper : 2^b * (a^r)^h = 2^(b + u*r*h) := by
    rw [pow_add, pow_mul 2 (u*r), pow_mul 2 u]
  have le := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (lower.trans (cap.trans upper.le))
  unfold h at le
  omega

end Direct.Section.Depth
