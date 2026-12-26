import Std

/-! Arithmetic of the three bounded-rank exclusions. -/
namespace AJT.Joining

/-- The independent-face degree inequality for a product annihilator. -/
theorem nullity (m r t q h a u : Nat)
    (rank : r ≤ a + u) (inside : a ≤ 1 + 2*q + h)
    (outside : u + 5 + 5*q + h ≤ m + t) :
    r + 4 + 3*q ≤ m + t := by omega

theorem noTwo (m a h k w : Nat) (dim : a+k = 11)
    (inside : a ≤ 5+h) (large : k ≥ 2) (length : m ≥ 12)
    (outside : w+a+h ≤ m) (pencil : m-12+2*(k-2) ≤ w) : False := by
  omega

/-- The sizes and nullities of overlapping nine-label pieces. -/
theorem overlap (u v : Nat) (common : v < 3)
    (small : v = 2 → 7 ≤ u) (circuit : v = 1 → 5 ≤ u)
    (low : u + 14 ≤ 18)
    (high : v = 0 → u + 17 ≤ 18) : u ≤ 1 := by omega

theorem terminal12 (k h c w : Nat)
    (hh : h ≤ 3) (kk : k + h ≥ 5) (cc : c ≤ 2)
    (budget : w + h ≤ 15 + k) (one : c ≤ 1 → 5*(k+1) ≤ w)
    (two : c = 2 → 10+4*(k-1) ≤ w) :
    h = 3 ∧ k = 2 ∧ c = 2 ∧ w = 14 := by omega

theorem weights12 (a b c d : Nat)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (total : a+b+c+d = 14) (small : a+b+c ≥ 10) :
    c = 4 ∧ d = 4 ∧ ((a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3)) := by omega

/-- The degree and length changes at a critical pivot. -/
theorem shift (e j s N M : Nat) (sz : N ≤ 3*e+13+2*j)
    (support : 2 ≤ s) (fits : s ≤ e+1) (cost : M+s+1 ≤ N) :
    M ≤ 3*(e+1-s)+13+2*(j+s-2) ∧ e+1-s < e := by omega

theorem unshifted (e j s N M : Nat) (sz : N ≤ 3*e+13+2*j)
    (support : 1 ≤ s) (fits : s ≤ e) (cost : M+s+1 ≤ N) :
    M ≤ 3*(e-s)+13+2*(j+s) ∧ e-s < e := by omega

def covered (e j : Nat) : Prop :=
  3 ≤ j ∨ (j = 2 ∧ 1 ≤ e) ∨ (j = 1 ∧ 2 ≤ e)

theorem critical (e j s : Nat)
    (initial : covered e j) (support : 2 ≤ s) (fits : s ≤ e+1)
    (last : ¬covered (e+1-s) (j+s-2)) :
    (e = 1 ∧ j = 2) ∨ (e = 2 ∧ j = 1) := by
  unfold covered at *
  omega

theorem hit17 (q m : Nat) (lo : 5 ≤ q)
    (hi : m ≤ 36) (rank : 16 + 5 + 3*q ≤ m) :
    q = 5 ∧ m = 36 ∧ covered q 1 ∧ m-1-q = 3*q+13+2*1 := by
  unfold covered
  omega

/-- Affine coordinates after normalizing three noncollinear points.
A fourth point off the sides and using only the three old directions
would have to satisfy h = 1 and -h = 1. -/
theorem directions : ∀ x y : Fin 5, x ≠ 0 → y ≠ 0 →
    (x+y = 0) → (x=1 ∨ x+y=1) → (y=1 ∨ x+y=1) → False := by
  decide +kernel

theorem projected22 (a b c d : Nat)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (total : a+b+c+d ≤ 20) (pair : 9 ≤ a+b) :
    b = 5 ∧ c = 5 ∧ ((a = 4 ∧ (d = 5 ∨ d = 6)) ∨ (a = 5 ∧ d = 5)) := by
  omega

#print axioms nullity
#print axioms noTwo
#print axioms overlap
#print axioms terminal12
#print axioms weights12
#print axioms shift
#print axioms unshifted
#print axioms critical
#print axioms hit17
#print axioms directions
#print axioms projected22
end AJT.Joining
