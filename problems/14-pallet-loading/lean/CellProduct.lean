import CellPairs

/-!
The count identities supplied by the two virtual intervals reduce the
southwest probe to four scalar inequalities. Neither the arithmetic
constants nor the tile dimensions are bounded here.
-/
namespace PalletLoading.Cells

/-- The contribution of an addressed pair of bits. -/
def joint (x y : Bool) : ℕ := x.toNat * y.toNat

theorem joint_bounds (x y : Bool) :
    joint x y ≤ x.toNat ∧ joint x y ≤ y.toNat ∧
      x.toNat + y.toNat ≤ joint x y + 1 := by
  cases x <;> cases y <;> decide

theorem bit_bound (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

/-- The graph of a binary product has four supporting inequalities.
The integer Z is written as a difference p−q without truncation. -/
theorem joint_iff (x y : Bool) (p q : ℕ) :
    joint x y + q = p ↔ q ≤ p ∧ p ≤ x.toNat + q ∧ p ≤ y.toNat + q ∧
      x.toNat + y.toNat + q ≤ p + 1 := by
  cases x <;> cases y <;> simp only [joint,Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Each resulting inequality reads at most one comparison of each axis. -/
theorem four_tests {x y : Bool} {δ θ l r u v c : ℕ}
    (sx : x.toNat + u = δ + θ) (sy : y.toNat + v = l + r) :
    joint x y + c = l + δ ↔ c ≤ l + δ ∧ l + u ≤ c + θ ∧
      δ + v ≤ c + r ∧ θ + r + c ≤ u + v + 1 := by
  rw [joint_iff]
  omega

theorem joint_zero_one {x y : Bool} (h : x = false ∨ y = false) :
    joint x y = 0 := by
  rcases h with h|h <;> simp [joint,h]

/-- Opposite products have a fixed factor each. Equality propagates
from an assignment with a matching pair of endpoint indicators.
The X-axis side is picked by the fixed Y bit and conversely. -/
theorem crossed {xf yf x y x' y' : Bool} {u v c : ℕ} {p q p' q' : Bool → ℕ}
    (sx : x.toNat + u = p false + p true) (sy : y.toNat + v = q false + q true)
    (sx' : x'.toNat + u = p' false + p' true) (sy' : y'.toNat + v = q' false + q' true)
    (matchX : p' yf = p yf) (matchY : q' xf = q xf)
    (old : joint x' yf + joint xf y' + c = q' false + p' false) :
    joint x yf + joint xf y + c = q false + p false := by
  cases xf <;> cases yf <;>
    simp only [joint,Bool.toNat_false,Bool.toNat_true,Nat.mul_one,Nat.one_mul,
      Nat.zero_mul,Nat.mul_zero] at * <;> omega

/-- The constant term from subtracting the southwest corner.
If the corresponding corner test fails, the relevant end
exclusion is exactly the width or height of that corner. -/
theorem southwest (x y : ℤ) (c e l d : Bool)
    (hl : c = false → l = e) (hd : e = false → d = c) :
    x * c.toNat + y * e.toNat - (joint c e : ℤ) -
      (x - l.toNat) * c.toNat - (y - d.toNat) * e.toNat =
    (l.toNat : ℤ) + d.toNat - (c || e).toNat := by
  cases c <;> cases e <;> cases l <;> cases d <;> simp [joint] at * <;> omega

end PalletLoading.Cells
