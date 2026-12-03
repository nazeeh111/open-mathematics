import Std

/-! Arithmetic of the three marked pairs 01, 02, 34. A mask encodes a subset
of the eight qubits, least-significant bit first. Quantum positivity and
the flat rank identities are derived in separable-pairs.md and six_count.md. -/
namespace AME86.SeparableEdges

def rows : List (Nat × Nat × Int) := [
  (0, 231, 1782), (0, 248, 972), (0, 250, 324), (0, 253, 972),
  (0, 255, 486), (5, 229, 216), (5, 250, 648), (24, 231, 162),
  (24, 248, 270), (24, 249, 486), (24, 250, 378), (24, 251, 378),
  (24, 252, 486), (24, 253, 270), (24, 254, 378), (252, 250, 16),
  (252, 251, 32), (252, 254, 16), (250, 252, 16), (231, 235, 4),
  (231, 237, 8), (231, 238, 4), (231, 243, 4), (231, 245, 8),
  (231, 246, 4)]

def factor (pt sector mask i : Nat) : Int :=
  if pt.testBit i then
    if sector.testBit i then (if mask.testBit i then 3 else 0)
    else (if mask.testBit i then -1 else 2)
  else if sector.testBit i && mask.testBit i then -1 else 1

/-- Tensor the two-entry sector rows in little-endian mask order. -/
def sectorRow (pt t : Nat) (w : Int) : List Int :=
  (List.range 8).foldl (fun values i =>
    values.map (· * factor pt t 0 i) ++
      values.map (· * factor pt t (2^i) i)) [w]

def total : List Int := rows.foldl (fun v (pt,t,w) =>
  List.zipWith (· + ·) v (sectorRow pt t w)) (List.replicate 256 0)

def scaledPurity (s : Nat) : Option Int :=
  let k := ((List.range 8).filter (fun i => s.testBit i)).length
  if k ≤ 4 then some (2 ^ (4-k))
  else if [255,252,250,231].contains s then some 1 else none

def coefficients := ((List.range 256).map scaledPurity).zip total

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem farkasArithmetic :
    total.length = 256 ∧
    (rows.all fun (pt,_,w) =>
      [0,3,5,24,252,250,231].contains pt && decide (0 < w)) = true ∧
    (coefficients.all fun (p,c) => p.isSome || c == 0) = true ∧
    (coefficients.map fun (p,c) => p.getD 0 * c).sum = -3888 := by
  decide +kernel

#print axioms farkasArithmetic
end AME86.SeparableEdges
