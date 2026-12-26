import Std

/-! Numerical implications for order 26. These are independent of
the geometric proof of the inequalities used as hypotheses. -/
namespace AJT.Columns

theorem project (q h a k c w : Nat)  (hh : h ≤ q)
    (dim : a + k = 26) (contraction : a ≤ 1 + 2*q + h)
    (count : k + c + 5*q + h ≤ 47) (budget : w + h ≤ 26 + k) :
    q ≤ 7 ∧ k ≥ 4 ∧ k + 2*q + h ≥ 25 ∧
    c + 3*q ≤ 22 ∧ w ≤ 2*k + 1 + 2*q := by
  omega

theorem outside (k : Nat) (codim : 0 < k) (upper : k ≤ 10)
    (first : 8 ≤ 2*k+4) (higher : 2 ≤ k → 12+k-2 ≤ 2*k+4) :
    7 ≤ k+1 ∧ k+1 ≤ 11 := by omega

theorem heavy (p b j l : Nat) (small : b + j ≤ 2)
    (large : 5 ≤ p) (dim : 0 < l) :
    2*(b+j+l+1+b) < 3+p+2*b+l*(l+1)/2 := by

  cases l with
  | zero => omega
  | succ n =>
    have h₁ : n ≤ n*n := by
      cases n with
      | zero => decide
      | succ x =>
        exact Nat.le_mul_of_pos_right _ (by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- In the low-rank quotient, an independent set of two triples
can have surplus two before homogenization. -/
theorem homogeneous (s p u v g : Nat)
    (range : 11 ≤ s) (triple : g ≤ 2)
    (whereTriple : g ≠ 0 → s = 13)
    (unions : p > 0 → s + 2*p ≤ u + 12) :
    2*p+g ≤ u+2 ∧ 2*p ≤ u+v+1 := by omega

theorem pencil (p s u : Nat) (rows : 1 ≤ p ∧ p ≤ 6)
    (failed : u + 12 < s + 2*p) :
    13-2*p ≤ s-u ∧ (13-2*p)+(p-1) = 10-p+2 ∧
      (13-2*p)+2*(p-1) = 11 := by omega

theorem quotientDimension (c b μ η : Nat)
    (lo : 10 ≤ c) (hi : c ≤ 13) (branches : 2*μ+η ≤ b-4)
    (bhi : b ≤ 7) :
    μ ≤ 1 ∧ η ≤ 3 ∧ 6 ≤ c-4+μ ∧ c-3+1 ≤ 11 ∧
    (η = 3 → μ = 0 ∧ b = 7) := by omega

theorem lineCount (n p l : Nat)
    (formula : n = 5*p+1) (count : p ≥ 31)
    (few : l ≤ 4) :
    n - l*p ≥ 32 := by
  have := Nat.mul_le_mul_right p few
  omega

def size (n : Nat) : Nat := (5^n - 1) / 4

theorem projectiveSizes :
    size 3 = 31 ∧ size 4 = 156 ∧ size 5 = 781 ∧
    size 4 - size 3 = 125 ∧ size 5 - size 4 = 625 := by
  decide +kernel

#print axioms project
#print axioms outside
#print axioms heavy
#print axioms homogeneous
#print axioms pencil
#print axioms quotientDimension
#print axioms lineCount
#print axioms projectiveSizes
end AJT.Columns
