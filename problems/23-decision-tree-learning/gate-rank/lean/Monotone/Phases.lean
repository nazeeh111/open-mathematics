import Monotone.Rank
import Mathlib.Tactic.Ring

/-! Fee arithmetic for the two-stage plan. P is the product of the
prices of the expensive requests. A zero exponent in the second
phase also covers the original one-stage search. -/
namespace CubeTree.Phases

theorem two {a b P v : ℕ} (first : 2^a * P ≤ 2*v) (last : 2^b * P ≤ 2*v) :
    2^(a+b) * P^2 ≤ 4*v^2 := by
  calc
    _ = (2^a * P) * (2^b * P) := by rw [pow_add]; ring
    _ ≤ (2*v) * (2*v) := Nat.mul_le_mul first last
    _ = _ := by ring

theorem small {P v c : ℕ} (fits : P ≤ v) (gap : 2*P ≤ v ∨ 2 ≤ c) :
    2^16 * P^16 ≤ 2^(8*c) * v^16 := by
  rcases gap with left|right
  · rw [← mul_pow]
    apply (Nat.pow_le_pow_left left 16).trans
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left fits 16)

theorem spare {a b k c P v : ℕ} (pos : 0 < P) (fits : P ≤ v)
    (gap : 2*P ≤ v ∨ 2 ≤ c) (paid : 2^(k+8*c) ≤ P^18)
    (first : 2^a * P ≤ 2*v) (last : 2^b * P ≤ 2*v) :
    2^(k+a+b+14) ≤ v^18 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(8*c) * P^2 from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos))
  calc
    _ = 2^(k+8*c) * (2^(a+b)*P^2) * 2^14 := by
      simp only [pow_add]
      ring
    _ ≤ P^18 * (4*v^2) * 2^14 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul paid (two first last))
    _ = (2^16 * P^16) * (P^2 * v^2) := by ring
    _ ≤ (2^(8*c) * v^16) * (P^2 * v^2) := Nat.mul_le_mul_right _ (small fits gap)
    _ = _ := by ring

theorem single {a P v : ℕ} (big : v < 2*P) (pay : 2^a * P ≤ 2*v) : a ≤ 1 := by
  by_contra too
  have h : 2^2 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have k := (Nat.mul_le_mul_right P h).trans pay
  change 4 * P ≤ 2*v at k
  omega

theorem large {a b k P v u w : ℕ} (big : v < 2*P)
    (first : 2^a * P ≤ 2*v) (last : 2^b * P ≤ 2*v)
    (child : 2^(k+12) ≤ u^2) (parent : 2*u ≤ w) :
    2^(k+a+b+12) ≤ w^2 := by
  have x := single big first
  have y := single big last
  calc
    _ ≤ 2^(k+12+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(k+12) * 2^2 := pow_add _ _ _
    _ ≤ u^2 * 2^2 := Nat.mul_le_mul_right _ child
    _ = (2*u)^2 := by ring
    _ ≤ w^2 := Nat.pow_le_pow_left parent _

end CubeTree.Phases
