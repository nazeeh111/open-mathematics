import Lean

namespace DecisionTreeLearning

inductive FullBinaryTree where
  | leaf
  | branch (left right : FullBinaryTree)

open FullBinaryTree

/-- Depth-cap cells for leaves terminating strictly before the cap.
Each entry is the remaining depth, so its cell count is a power of two. -/
def shallowExponents : Nat → FullBinaryTree → List Nat
  | 0, _ => []
  | k + 1, leaf => [k + 1]
  | k + 1, branch left right => shallowExponents k left ++ shallowExponents k right

/-- Number of nodes at the cap, including leaves at exactly that depth. -/
def frontierCount : Nat → FullBinaryTree → Nat
  | 0, _ => 1
  | _ + 1, leaf => 0
  | k + 1, branch left right => frontierCount k left + frontierCount k right

def dyadicSum (exponents : List Nat) : Nat :=
  (exponents.map (fun i => 2 ^ i)).sum

private theorem dyadicSumAppend (xs ys : List Nat) :
    dyadicSum (xs ++ ys) = dyadicSum xs + dyadicSum ys := by
  unfold dyadicSum
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons]
    rw [ih, Nat.add_assoc]

theorem frontierCoverage (cap : Nat) (tree : FullBinaryTree) :
    dyadicSum (shallowExponents cap tree) + frontierCount cap tree = 2 ^ cap := by
  induction cap generalizing tree with
  | zero => simp [shallowExponents, frontierCount, dyadicSum]
  | succ k ih =>
    cases tree with
    | leaf => simp [shallowExponents, frontierCount, dyadicSum]
    | branch left right =>
      simp only [shallowExponents, frontierCount, dyadicSumAppend, Nat.pow_succ, Nat.mul_two]
      have hl := ih left
      have hr := ih right
      omega

/-- Popcount computed by summing the binary remainders. -/
def binaryWeight (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + binaryWeight (n / 2)
termination_by n
decreasing_by omega

private theorem binaryWeightStep (n : Nat) :
    binaryWeight n = n % 2 + binaryWeight (n / 2) := by
  by_cases h : n = 0
  · subst n
    simp
  · rw [binaryWeight, if_neg h]

private theorem binaryWeightPow (d : Nat) : binaryWeight (2 ^ d) = 1 := by
  induction d with
  | zero =>
    change binaryWeight 1 = 1
    rw [binaryWeightStep 1]
    change 1 + binaryWeight 0 = 1
    simp [binaryWeight]
  | succ d ih =>
    rw [Nat.pow_succ]
    rw [binaryWeightStep (2 ^ d * 2)]
    have hd : 2 ^ d * 2 / 2 = 2 ^ d := by omega
    have hm : 2 ^ d * 2 % 2 = 0 := by omega
    simp [hd, hm, ih]

private theorem binaryWeightAddPow (n d : Nat) :
    binaryWeight (n + 2 ^ d) ≤ binaryWeight n + 1 := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [binaryWeightPow, binaryWeight]
    · have hs : n / 2 < n := by omega
      rw [binaryWeightStep (n + 2 ^ d), binaryWeightStep n]
      cases d with
      | zero =>
        simp only [Nat.pow_zero]
        by_cases h : n % 2 = 0
        · have hdiv : (n + 1) / 2 = n / 2 := by omega
          have hmod : (n + 1) % 2 = 1 := by omega
          simp [hdiv, hmod, h, Nat.add_comm]
        · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          have carry := ih (n / 2) hs 0
          simp only [hdiv, hmod, Nat.zero_add]
          simp only [Nat.pow_zero] at carry
          omega
      | succ d =>
        rw [Nat.pow_succ]
        have hdiv : (n + 2 ^ d * 2) / 2 = n / 2 + 2 ^ d := by omega
        have hmod : (n + 2 ^ d * 2) % 2 = n % 2 := by omega
        rw [hdiv, hmod]
        have h := ih (n / 2) hs d
        omega

theorem binaryWeightDyadicSum (exponents : List Nat) :
    binaryWeight (dyadicSum exponents) ≤ exponents.length := by
  induction exponents with
  | nil => simp [dyadicSum, binaryWeight]
  | cons d ds ih =>
    have h := binaryWeightAddPow (dyadicSum ds) d
    have hsum : dyadicSum (d :: ds) = dyadicSum ds + 2 ^ d := by
      simp [dyadicSum, Nat.add_comm]
    rw [hsum, List.length_cons]
    omega

theorem frontierPopcountLowerBound (cap : Nat) (tree : FullBinaryTree) :
    binaryWeight (2 ^ cap - frontierCount cap tree) ≤ (shallowExponents cap tree).length := by
  have h := frontierCoverage cap tree
  have hsub : 2 ^ cap - frontierCount cap tree = dyadicSum (shallowExponents cap tree) := by
    omega
  rw [hsub]
  exact binaryWeightDyadicSum _

end DecisionTreeLearning
