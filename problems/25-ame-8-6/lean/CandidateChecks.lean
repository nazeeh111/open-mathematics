import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.NormNum

/-! Exact minor checks for the graph weights in `candidate.py`. -/

namespace AME86.Candidate

def sites : List Nat := List.range 8

def pairs : List (Nat × Nat) :=
  sites.flatMap fun i => (sites.filter (i < ·)).map fun j => (i, j)

def binaryWeight (i j : Nat) : Int :=
  if min i j / 4 = max i j / 4 ∨ max i j = min i j + 4 then 1 else 0

def ternaryWeights : List Int :=
  [2, 2, 1, 2, 0, 0, 0,
    1, 2, 0, 2, 0, 0,
    2, 0, 0, 2, 0,
    0, 0, 0, 2,
    1, 2, 2,
    2, 2,
    1]

def ternaryWeight (i j : Nat) : Int :=
  ((((pairs.zip ternaryWeights).find? fun e => e.1 == (min i j, max i j)).map
      Prod.snd).getD 0)

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def cuts : List (List Nat) := (choose 3 (sites.drop 1)).map (0 :: ·)

def complement (cut : List Nat) : List Nat := sites.filter (!cut.contains ·)

/-- Laplace expansion along the first row of a square submatrix. -/
def minor (weight : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | i :: rows, cols =>
    (cols.zipIdx.map fun (j, k) =>
      (-1 : Int) ^ k * weight i j * minor weight rows (cols.eraseIdx k)).sum

/-- Among the minors of order at most four, find the largest order with
nonzero determinant modulo `prime`. -/
def minorRank (prime : Int) (weight : Nat → Nat → Int) (cut : List Nat) : Nat :=
  ([4, 3, 2, 1].find? fun k =>
    (choose k cut).any fun rows =>
      (choose k (complement cut)).any fun cols =>
        minor weight rows cols % prime != 0).getD 0

def rankPairs : List (Nat × Nat) :=
  cuts.map fun cut => (minorRank 2 binaryWeight cut, minorRank 3 ternaryWeight cut)

set_option maxRecDepth 100000 in
theorem rankPairHistogram :
    cuts.length = 35 ∧ rankPairs.count (4, 4) = 28 ∧
    rankPairs.count (3, 4) = 4 ∧ rankPairs.count (2, 2) = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem deficientCuts :
    (cuts.zip rankPairs).filter (fun e => e.2 != (4, 4)) =
      [([0, 1, 2, 7], (3, 4)),
       ([0, 1, 3, 6], (3, 4)),
       ([0, 1, 4, 5], (2, 2)),
       ([0, 2, 3, 5], (3, 4)),
       ([0, 2, 4, 6], (2, 2)),
       ([0, 3, 4, 7], (2, 2)),
       ([0, 5, 6, 7], (3, 4))] := by
  decide +kernel

open scoped BigOperators

/-- Pointwise unit-modulus phases give normalized amplitudes at the stated scale. -/
theorem unitPhaseNormalization
    (phase : (Fin 8 → Fin 2 × Fin 3) → ℂ)
    (h : ∀ f, Complex.normSq (phase f) = 1) :
    (∑ f, Complex.normSq ((1296 : ℂ)⁻¹ * phase f)) = 1 := by
  have hc : Complex.normSq (1296 : ℂ) = 1679616 := by
    rw [show (1296 : ℂ) = (↑(1296 : ℕ) : ℂ) by norm_num, Complex.normSq_natCast]
    norm_num
  simp only [map_mul, map_inv₀, h, hc, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  norm_num

end AME86.Candidate

#print axioms AME86.Candidate.rankPairHistogram
#print axioms AME86.Candidate.deficientCuts
#print axioms AME86.Candidate.unitPhaseNormalization
