import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The numerical rank bound from the split symmetry enumerator inequalities. -/

namespace AME86.SymmetryCount

theorem sizeBound (a b c d M : ℝ)
    (size : M = 1 + a + b + c + d)
    (odd : a + c ≤ M / 2)
    (plus : 0 ≤ 24 + 4 * (a - c) - 8 * d)
    (minus : 0 ≤ 24 - 4 * (a - c) - 8 * d)
    (shadow : 0 ≤ 252 - 8 * a - 12 * b + 28 * d) :
    M ≤ 48 := by
  linarith

theorem rankBound (a b c d : ℝ) (k : ℕ)
    (size : ((2 ^ k : ℕ) : ℝ) = 1 + a + b + c + d)
    (odd : a + c ≤ ((2 ^ k : ℕ) : ℝ) / 2)
    (plus : 0 ≤ 24 + 4 * (a - c) - 8 * d)
    (minus : 0 ≤ 24 - 4 * (a - c) - 8 * d)
    (shadow : 0 ≤ 252 - 8 * a - 12 * b + 28 * d) :
    k ≤ 5 := by
  have h := sizeBound _ _ _ _ _ size odd plus minus shadow
  have hnat : 2 ^ k ≤ 48 := by exact_mod_cast h
  by_contra! hk
  have hlower : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Binary coordinates are stored as the three polynomial coefficient bits. -/
def dot (a x : Nat) : Nat :=
  (([0, 1, 2].filter fun i => a.testBit i && x.testBit i).length) % 2

/-- Multiplication by the residue of (X) modulo (X^3+X+1) over (F_2). -/
def twist (a : Nat) : Nat :=
  ((2 * a) % 8) ^^^ (if a.testBit 2 then 3 else 0)

def labels (a u v : Nat) : List (Nat × Nat) :=
  (List.range 8).map fun x => ((dot a x + u) % 2, (dot (twist a) x + v) % 2)

def code : List (List (Nat × Nat)) :=
  (List.range 8).flatMap fun a =>
    (List.range 2).flatMap fun u => (List.range 2).map (labels a u)

def weight (word : List (Nat × Nat)) : Nat :=
  (word.filter fun x => x != (0, 0)).length

def symplectic (u v : List (Nat × Nat)) : Nat :=
  ((u.zipWith (fun a b => a.1 * b.2 + a.2 * b.1) v).sum) % 2

set_option maxRecDepth 10000 in
theorem codeCounts :
    code.length = 32 ∧ code.Nodup ∧
      (code.map weight).count 0 = 1 ∧
      (code.map weight).count 6 = 28 ∧
      (code.map weight).count 8 = 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem codeIsotropicCheck :
    code.all (fun u => code.all fun v => symplectic u v == 0) = true := by
  decide +kernel

theorem codeIsotropic (u v : List (Nat × Nat)) (hu : u ∈ code) (hv : v ∈ code) :
    symplectic u v = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp codeIsotropicCheck u hu) v hv
  simpa using h

/-- Addition of two words, coordinatewise in the binary label pairs. -/
def addWords (u v : List (Nat × Nat)) : List (Nat × Nat) :=
  u.zipWith (fun a b => ((a.1 + b.1) % 2, (a.2 + b.2) % 2)) v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem codeClosedCheck :
    code.all (fun u => code.all fun v => code.contains (addWords u v)) = true := by
  decide +kernel

theorem codeClosed (u v : List (Nat × Nat)) (hu : u ∈ code) (hv : v ∈ code) :
    addWords u v ∈ code := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp codeClosedCheck u hu) v hv
  simpa using h

end AME86.SymmetryCount

#print axioms AME86.SymmetryCount.rankBound
#print axioms AME86.SymmetryCount.codeCounts
#print axioms AME86.SymmetryCount.codeIsotropic
#print axioms AME86.SymmetryCount.codeClosed
