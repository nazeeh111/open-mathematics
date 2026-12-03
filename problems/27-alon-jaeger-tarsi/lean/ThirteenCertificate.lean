import SplitCertificate
import ThirteenWeights

set_option maxRecDepth 100000
set_option maxHeartbeats 90000000

namespace AJTThirteen
open AJTSplit

def freeCells : List (Nat × Nat × Nat) :=
  ([0,1] : List Nat).flatMap fun k =>
    ((pairs 13).filter fun (a,b) => a != 0 && !zeros13.contains (k,a,b)).map
      fun (a,b) => (k,a,b)

/-- Contribution to the weight-(1,w) or weight-(2,w) cell. -/
def momentCell (k u v : Nat) : Int :=
  if u == 1 then 12 * moment13 k v 1 else if u == 2 then moment13 k v 2 else 0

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

def shapes : List Shape :=
  (List.range 14).flatMap fun z => ((pairs (13-z)).filter fun (s,t) =>
    s+t ≤ 13-z && t < 13-z).flatMap fun (s,t) =>
    ((partitions 4 (13-z-s-t) 0).filter fun r => r.all (· < 13-z)).map
      fun r => ⟨z,s,t,r⟩

/-- Deleting any one selected ratio leaves the other three sorted.
The sorted two endpoint counts start the five-entry signature. -/
def permitted (h : Shape) : Bool :=
  h.ratios.all fun r => (13-h.z-r != 5) ||
    allowed13.contains ([h.s,h.t] ++ h.ratios.erase r)

def shapeTerm (k : Nat) (h : Shape) : Term :=
  let f := fun r o => moment13 k (13-h.z-r) o
  ⟨-4*(f h.s 1 + f h.t 1 + (h.ratios.map (fun r => f r 2)).sum),78⟩

def data : Int × List Term :=
  let base := aggregate 13 scale13 margin13 dual13 zeros13
  let adjusted := base.2.zipWith (fun t (k,a,b) =>
      { t with c := t.c + momentCell k a b + (if a == b then 0 else momentCell k b a) })
    freeCells
  let extras := ([0,1] : List Nat).flatMap fun k =>
    (shapes.filter fun h => k == 1 || permitted h).map (shapeTerm k)
  (base.1,adjusted ++ extras)

theorem cert13 : lower data = lower13 := by native_decide
#print axioms cert13
end AJTThirteen
