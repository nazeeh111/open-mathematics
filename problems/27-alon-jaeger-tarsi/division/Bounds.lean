import Std

/-! Arithmetic and support bounds in the order 27 argument.
No hypothesis asserts an instance of nowhere-zero avoidance. -/
namespace AJT.Division

theorem projection (q h a k c w : Nat) (hh : h ≤ q)
    (dim : a + k = 27) (gain : a ≤ 1 + 2*q + h)
    (dirs : k + c + 5*q + h ≤ 49) (labels : w + h ≤ 27 + k) :
    q ≤ 7 ∧ 5 ≤ k ∧ 26 ≤ k + 2*q + h ∧
    c + 3*q ≤ 23 ∧ w ≤ 2*k + 1 + 2*q := by omega

theorem endpoint (q h a k c : Nat) (hh : h ≤ q)
    (dim : a + k = 27) (gain : a ≤ 1 + 2*q + h)
    (dirs : k + c + 5*q + h ≤ 49) :
    (q = 7 → k ≤ 5 → a = 22 ∧ h = 7 ∧ k = 5) ∧
    (q = 4 → c = 11 → a = 9+h ∧ k+h = 18) ∧
    (q = 5 → c = 8 → a = 11+h ∧ k+h = 16) := by omega

theorem highSlack (k : Nat) (codim : 0 < k) (small : k ≤ 11)
    (single : 8 ≤ 2*k+4) (others : 2 ≤ k → k+10 ≤ 2*k+4) :
    7 ≤ k+1 ∧ k+1 ≤ 12 := by omega

theorem firstResidual (c b u v : Nat)
    (range : 10 ≤ c ∧ c ≤ 14) (hi : b ≤ 7)
    (slack : 5 + 2*u + v ≤ b) :
    u ≤ 1 ∧ v ≤ 2 ∧ 6 ≤ c-4+u ∧ c-3+1 ≤ 12 ∧
    (u = 1 → b = 7 ∧ v = 0) ∧ (v = 2 → b = 7 ∧ u = 0) := by omega

/-- The forbidden pencil in the eleven-check problem. -/
theorem eleven (p s u : Nat) (rows : 2 ≤ p ∧ p ≤ 7)
    (short : u + 14 < s + 2*p) :
    15-2*p ≤ s-u ∧ (15-2*p)+(p-2) = 11-p+2 ∧
    (15-2*p)+2*(p-2) = 11 := by omega

/-- The forbidden pencil in the eight-check problem. -/
theorem eight (p s u : Nat) (rows : 1 ≤ p ∧ p ≤ 4)
    (short : u + 8 < s + 2*p) :
    9-2*p ≤ s-u ∧ (9-2*p)+(p+1) = 8-p+2 ∧
    (9-2*p)+2*(p+1) = 11 := by omega

theorem projectionSizes (s t : Nat)
    (sizes : (s = 6 ∧ 11 ≤ t ∧ t ≤ 12) ∨
             (s = 7 ∧ t = 9) ∨ (s = 8 ∧ t = 8)) :
    t - 2 ≥ 6 ∧ (t+s-6)-(t-2) ≤ 4 ∧
    t - 2 + (2 - (8-s)) ≥ 7 ∧ t - 2 + (3 - (8-s)) ≥ 9 := by omega

/-- The reduction for a minimal code with three independent
words of weight four and no zero column. -/
theorem sparse (n a b c : Nat) (positions : n = a+b+c)
    (large : 9 ≤ n) (total : a+2*b+3*c = 12) :
    n ≤ 12 ∧ b + 2*c ≤ 3 := by omega

theorem uniquePoint (n : Nat) (long : 8 < n) :
    n-4 < 2*(n-6) := by omega

#print axioms projection
#print axioms endpoint
#print axioms highSlack
#print axioms firstResidual
#print axioms eleven
#print axioms eight
#print axioms projectionSizes
#print axioms sparse
#print axioms uniquePoint

end AJT.Division
