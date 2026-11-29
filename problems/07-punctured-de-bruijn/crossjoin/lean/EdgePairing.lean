import Lean

namespace Golomb.CrossJoin

/-- The two edge differences agree modulo N after choosing an orientation. -/
def SameLength (N x y : Int) : Prop := N ∣ x-y ∨ N ∣ x+y

/-- The six edges AB, AC, AD, BC, BD, CD have one of their 15 perfect matchings,
    with equal unoriented distance in each pair. -/
def EdgePairing (N a b c d : Int) : Prop :=
  (SameLength N (a-b) (a-c) ∧ SameLength N (a-d) (b-c) ∧ SameLength N (b-d) (c-d))
  ∨ (SameLength N (a-b) (a-c) ∧ SameLength N (a-d) (b-d) ∧ SameLength N (b-c) (c-d))
  ∨ (SameLength N (a-b) (a-c) ∧ SameLength N (a-d) (c-d) ∧ SameLength N (b-c) (b-d))
  ∨ (SameLength N (a-b) (a-d) ∧ SameLength N (a-c) (b-c) ∧ SameLength N (b-d) (c-d))
  ∨ (SameLength N (a-b) (a-d) ∧ SameLength N (a-c) (b-d) ∧ SameLength N (b-c) (c-d))
  ∨ (SameLength N (a-b) (a-d) ∧ SameLength N (a-c) (c-d) ∧ SameLength N (b-c) (b-d))
  ∨ (SameLength N (a-b) (b-c) ∧ SameLength N (a-c) (a-d) ∧ SameLength N (b-d) (c-d))
  ∨ (SameLength N (a-b) (b-c) ∧ SameLength N (a-c) (b-d) ∧ SameLength N (a-d) (c-d))
  ∨ (SameLength N (a-b) (b-c) ∧ SameLength N (a-c) (c-d) ∧ SameLength N (a-d) (b-d))
  ∨ (SameLength N (a-b) (b-d) ∧ SameLength N (a-c) (a-d) ∧ SameLength N (b-c) (c-d))
  ∨ (SameLength N (a-b) (b-d) ∧ SameLength N (a-c) (b-c) ∧ SameLength N (a-d) (c-d))
  ∨ (SameLength N (a-b) (b-d) ∧ SameLength N (a-c) (c-d) ∧ SameLength N (a-d) (b-c))
  ∨ (SameLength N (a-b) (c-d) ∧ SameLength N (a-c) (a-d) ∧ SameLength N (b-c) (b-d))
  ∨ (SameLength N (a-b) (c-d) ∧ SameLength N (a-c) (b-c) ∧ SameLength N (a-d) (b-d))
  ∨ (SameLength N (a-b) (c-d) ∧ SameLength N (a-c) (b-d) ∧ SameLength N (a-d) (b-c))

private theorem linearCombination {N x y z result : Int}
    (hx : N ∣ x) (hy : N ∣ y) (hz : N ∣ z) (i j k : Int)
    (identity : result = x*i + y*j + z*k) : N ∣ result := by
  rw [identity]
  exact Int.dvd_add
    (Int.dvd_add (Int.dvd_trans hx (Int.dvd_mul_right x i))
      (Int.dvd_trans hy (Int.dvd_mul_right y j)))
    (Int.dvd_trans hz (Int.dvd_mul_right z k))

private theorem cancelWithBezout {N m x u v : Int} (h : N ∣ m*x)
    (bezout : N*u + m*v = 1) : N ∣ x := by
  have h₁ : N ∣ (N*u)*x := Int.dvd_trans
    (Int.dvd_mul_right N u) (Int.dvd_mul_right (N*u) x)
  have h₂ : N ∣ (m*v)*x := by
    rw [Int.mul_comm m v, Int.mul_assoc, Int.mul_comm v]
    exact Int.dvd_trans h (Int.dvd_mul_right (m*x) v)
  have sum := Int.dvd_add h₁ h₂
  rw [← Int.add_mul, bezout, Int.one_mul] at sum
  exact sum

private theorem cancelTwo {N x : Int} (odd : N % 2 = 1)
    (h : N ∣ 2*x) : N ∣ x := by
  exact cancelWithBezout (u := 1) (v := -(N/2)) h (by omega)

/-- A perfect pairing of the six unoriented edge distances of four distinct
    residues modulo an odd modulus places the four points in a single coset
    of the subgroup killed by seven. -/
theorem sevenCosetOfEdgePairing (N a b c d : Int)
    (odd : N % 2 = 1)
    (ab : ¬ N ∣ a-b) (ac : ¬ N ∣ a-c) (ad : ¬ N ∣ a-d)
    (bc : ¬ N ∣ b-c) (bd : ¬ N ∣ b-d) (cd : ¬ N ∣ c-d)
    (pairing : EdgePairing N a b c d) :
    (N ∣ 7*(a-b)) ∧ (N ∣ 7*(a-c)) ∧ (N ∣ 7*(a-d)) := by
  unfold EdgePairing SameLength at pairing
  rcases pairing with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (ad (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
    · exact False.elim (bc (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (ad (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact ⟨linearCombination x y z 4 (-1) (-2) (by omega),
        linearCombination x y z 3 1 2 (by omega),
        linearCombination x y z 2 3 (-1) (by omega)⟩
    · exact False.elim (bd (linearCombination x y z 0 0 1 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 0 (-1) (by omega)))
    · exact ⟨linearCombination x y z 3 1 (-2) (by omega),
        linearCombination x y z 4 (-1) 2 (by omega),
        linearCombination x y z 2 3 1 (by omega)⟩
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z 0 0 1 (by omega)))
    · exact ⟨linearCombination x y z 4 (-1) (-2) (by omega),
        linearCombination x y z 2 3 (-1) (by omega),
        linearCombination x y z 3 1 2 (by omega)⟩
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (ac (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
    · exact False.elim (bd (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (ac (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
    · exact False.elim (bd (linearCombination x y z 0 0 1 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (bd (linearCombination x y z (-1) 0 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 0 (-1) (by omega)))
    · exact ⟨linearCombination x y z 3 1 (-2) (by omega),
        linearCombination x y z 2 3 1 (by omega),
        linearCombination x y z 4 (-1) 2 (by omega)⟩
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (bc (linearCombination x y z 0 0 1 (by omega)))
    · exact ⟨linearCombination x y z 3 2 (-1) (by omega),
        linearCombination x y z (-1) 4 (-2) (by omega),
        linearCombination x y z 1 3 2 (by omega)⟩
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (ac (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (bd (cancelTwo odd (linearCombination x y z (-1) 0 1 (by omega))))
    · exact False.elim (ac (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (bd (cancelTwo odd (linearCombination x y z (-1) 0 1 (by omega))))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (ab (linearCombination x y z 0 0 1 (by omega)))
    · exact ⟨linearCombination x y z 4 2 1 (by omega),
        linearCombination x y z 1 4 2 (by omega),
        linearCombination x y z 2 1 4 (by omega)⟩
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact ⟨linearCombination x y z 3 2 (-1) (by omega),
        linearCombination x y z 1 3 2 (by omega),
        linearCombination x y z (-1) 4 (-2) (by omega)⟩
    · exact False.elim (bd (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ac (linearCombination x y z 0 0 1 (by omega)))
    · exact ⟨linearCombination x y z 4 1 2 (by omega),
        linearCombination x y z 2 4 1 (by omega),
        linearCombination x y z 1 2 4 (by omega)⟩
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (bc (cancelTwo odd (linearCombination x y z (-1) 1 0 (by omega))))
    · exact False.elim (bc (cancelTwo odd (linearCombination x y z (-1) 1 0 (by omega))))
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
    · exact False.elim (ad (linearCombination x y z 1 0 0 (by omega)))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 0 (-1) (by omega)))
    · exact False.elim (ab (cancelTwo odd (linearCombination x y z 0 1 (-1) (by omega))))
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 (-1) 0 (by omega)))
    · exact False.elim (cd (linearCombination x y z 0 0 (-1) (by omega)))
    · exact False.elim (ab (cancelTwo odd (linearCombination x y z 0 1 (-1) (by omega))))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (cd (cancelTwo odd (linearCombination x y z 0 (-1) 1 (by omega))))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 1 0 (by omega)))
    · exact False.elim (ab (linearCombination x y z 0 0 1 (by omega)))
    · exact False.elim (cd (cancelTwo odd (linearCombination x y z 0 (-1) 1 (by omega))))
  · rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact False.elim (ab (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
    · exact False.elim (ac (cancelTwo odd (linearCombination x y z 1 0 1 (by omega))))
    · exact False.elim (ac (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))
    · exact False.elim (ac (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))
    · exact False.elim (ab (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))
    · exact False.elim (ab (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))
    · exact False.elim (ad (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))
    · exact False.elim (ad (cancelTwo odd (linearCombination x y z 1 1 0 (by omega))))

private theorem cancelSeven {N x : Int} (notDivisible : ¬ 7 ∣ N)
    (hx : N ∣ 7*x) : N ∣ x := by
  have residues : N%7 = 1 ∨ N%7 = 2 ∨ N%7 = 3 ∨
      N%7 = 4 ∨ N%7 = 5 ∨ N%7 = 6 := by omega
  rcases residues with h | h | h | h | h | h
  · exact cancelWithBezout (u := 1) (v := -(N/7)) hx (by omega)
  · exact cancelWithBezout (u := 4) (v := -4*(N/7)-1) hx (by omega)
  · exact cancelWithBezout (u := 5) (v := -5*(N/7)-2) hx (by omega)
  · exact cancelWithBezout (u := 2) (v := -2*(N/7)-1) hx (by omega)
  · exact cancelWithBezout (u := 3) (v := -3*(N/7)-2) hx (by omega)
  · exact cancelWithBezout (u := 6) (v := -6*(N/7)-5) hx (by omega)

/-- For four distinct residues with a perfect pairing, seven divides the
    odd modulus. -/
theorem sevenDividesOfEdgePairing (N a b c d : Int)
    (odd : N % 2 = 1)
    (ab : ¬ N ∣ a-b) (ac : ¬ N ∣ a-c) (ad : ¬ N ∣ a-d)
    (bc : ¬ N ∣ b-c) (bd : ¬ N ∣ b-d) (cd : ¬ N ∣ c-d)
    (pairing : EdgePairing N a b c d) : 7 ∣ N := by
  have hx := (sevenCosetOfEdgePairing N a b c d odd ab ac ad bc bd cd pairing).1
  by_cases divisible : 7 ∣ N
  · exact divisible
  · exact False.elim (ab (cancelSeven divisible hx))

private theorem powEightModSeven (k : Nat) : 8^k%7 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem threeDividesOfSevenDividesMersenne (n : Nat) (h : 7 ∣ 2^n-1) : 3 ∣ n := by
  have positive : 0 < 2^n := Nat.pow_pos (by decide)
  have powMod : 2^n%7 = 1 := by
    obtain ⟨k, hk⟩ := h
    omega
  have decompose : n = 3*(n/3) + n%3 := by omega
  conv at powMod => lhs; rw [decompose, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, powEightModSeven]
  have cases : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases cases with hr | hr | hr
  · exact Nat.dvd_iff_mod_eq_zero.mpr hr
  · rw [hr] at powMod
    contradiction
  · rw [hr] at powMod
    contradiction

end Golomb.CrossJoin
