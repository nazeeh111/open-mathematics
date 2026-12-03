import SplitCertificate
import FourteenWeights
import FourteenTable

set_option maxRecDepth 100000
set_option maxHeartbeats 90000000

namespace AJTFourteen
open AJTSplit

/-- Contribution to the weight-(1,w) or weight-(2,w) cell. -/
def momentCell (k u v : Nat) : Int :=
  if u == 1 then 13 * moment14 k v 1 else if u == 2 then moment14 k v 2 else 0

/-- All weakly increasing tuples of the given length and sum whose entries
are at least start. Filling the last entry by the remaining sum avoids
enumerating unused tails. -/
def partitions : Nat → Nat → Nat → List (List Nat)
  | 0, rem, _ => if rem == 0 then [[]] else []
  | 1, rem, start => if start ≤ rem then [[rem]] else []
  | len+2, rem, start =>
    ((List.range (rem/(len+2)+1)).filter fun a => start ≤ a).flatMap fun a =>
      (partitions (len+1) (rem-a) a).map (a :: ·)

structure Shape where
  z : Nat
  s : Nat
  t : Nat
  ratios : List Nat

def shapesAt (z : Nat) : List Shape :=
  ((pairs (14-z)).filter fun (s,t) =>
    s+t ≤ 14-z && t < 14-z).flatMap fun (s,t) =>
    ((partitions 4 (14-z-s-t) 0).filter fun r => r.all (· < 14-z)).map
      fun r => ⟨z,s,t,r⟩

/-- Deleting any one selected ratio leaves the other three sorted.
The sorted two endpoint counts start the five-entry signature. -/
def permitted (h : Shape) : Bool :=
  h.ratios.all fun r => (14-h.z-r != 5) ||
    (h.s == 0 && h.t == 4 && h.ratios.erase r == [0,0,1])

def chooseTwo (n : Nat) := n*(n-1)/2

/-- Counts of the eight block types obtained by choosing two rows of a column
pair. For h=(z,s,t,r1,...,r4), the seven coordinate classes represent
(0,0), (1,0), (0,1), (1,1), ..., (1,4) up to nonzero row scaling.
Only the two off-diagonal degree patterns interchange on transposition. -/
def blockPrice (k : Nat) (h : Shape) : Int :=
  let m := h.ratios.sum
  let same := (h.ratios.map chooseTwo).sum
  inventory14 0 * chooseTwo h.z +
    inventory14 1 * (h.z*(h.s+h.t)) +
    inventory14 (if k == 0 then 2 else 3) * (h.z*m) +
    inventory14 (if k == 0 then 3 else 2) * (chooseTwo h.s+chooseTwo h.t) +
    inventory14 4 * (h.s*h.t) +
    inventory14 5 * ((h.s+h.t)*m) +
    inventory14 6 * same +
    inventory14 7 * (chooseTwo m - same)

def shapeTerm (k : Nat) (h : Shape) : Term :=
  let f := fun r o => moment14 k (14-h.z-r) o
  let base := -4*(f h.s 1 + f h.t 1 + (h.ratios.map (fun r => f r 2)).sum)
  ⟨base + (if k == 0 then -(blockPrice k h) else blockPrice k h),91⟩

/-- Explicit, kernel-checked lookup avoids recomputing binomial sums in
thousands of calls. AJTFourteenTable.tableCorrect identifies the table with
the coefficient formula used in the split MacWilliams identities. -/
def table := AJTFourteenTable.values
def kval (i j : Nat) := (table.getD i []).getD j 0

def cellCoeff (k a b : Nat) : Int :=
  let start := (if k == 0 && a == 14 && b == 14 then scale14 else 0) -
    margin14 k a - (if a == b then 0 else margin14 k b)
  let base := if k == 1 then start - dual14 a b * 5^14 else
    (pairs 14).foldl (fun acc (i,j) => if dual14 i j == 0 then acc else
      acc + dual14 i j * (kval i a * kval j b +
        (if a == b then 0 else kval i b * kval j a))) start
  base + momentCell k a b + (if a == b then 0 else momentCell k b a)

def rowBound (k a : Nat) : Int :=
  margin14 k a * shell 14 a + ((List.range (15-a)).map fun delta =>
    let b := a+delta
    if a == 0 then (if b == 0 then cellCoeff k a b else 0)
    else if (if k == 0 then a+b ≤ 6 else b ≤ 2 ∨ (a = 1 ∧ b = 3)) then 0
    else penalty ⟨cellCoeff k a b,min (shell 14 a) (shell 14 b)⟩).sum

def profile (z : Nat) : Int :=
  (([0,1] : List Nat).map fun k =>
    (((shapesAt z).filter fun h => if k == 1 then 14-h.z > 4 else permitted h).map
      (fun h => penalty (shapeTerm k h))).sum).sum


def total := ((List.range 2).flatMap fun k => (List.range 15).map (rowBound k)).sum +
  ((List.range 15).map profile).sum
end AJTFourteen
