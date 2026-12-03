import Std
import SplitWeights

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

namespace AJTSplit

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def shell (n i : Nat) : Int := (choose n i : Int) * 4^i

def krav (n i t : Nat) : Int :=
  ((List.range (i+1)).map fun h =>
    (-1 : Int)^h * 4^(i-h) * choose t h * choose (n-t) (i-h)).sum

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).flatMap fun i =>
    ((List.range (n+1)).filter fun j => i ≤ j).map fun j => (i,j)

/-- A free cell has coefficient c and 0 ≤ cell ≤ cap. -/
structure Term where
  c : Int
  cap : Int

def penalty (u : Term) : Int := min 0 u.c * u.cap

/-- The scalar constant and free cells after subtracting the weighted
transform and margin equations from scale times W[n,n]. -/
def aggregate (n : Nat) (scale : Int) (margin dual : Nat → Nat → Int)
    (zeros : List (Nat × Nat × Nat)) : Int × List Term :=
  let idx := List.range (n+1)
  let ij := pairs n
  let table := idx.map fun i => idx.map (krav n i)
  let kval := fun i t => (table.getD i []).getD t 0
  let total := (idx.map fun i => (margin 0 i + margin 1 i) * shell n i).sum
  let cells := ([0,1] : List Nat).flatMap fun k => ij.map fun (a,b) =>
    let objective := if k == 0 && a == n && b == n then scale else 0
    let start := objective - margin k a - (if a == b then 0 else margin k b)
    let c := if k == 1 then start - dual a b * 5^n else
      ij.foldl (fun v (i,j) => if dual i j == 0 then v else
        let x := kval i a * kval j b
        let xt := if a == b then 0 else kval i b * kval j a
        v + dual i j * (x+xt)) start
    (k,a,b,c)
  cells.foldr (fun (k,a,b,c) (sum,free) =>
      if a == 0 then (sum + (if b == 0 then c else 0),free)
      else if zeros.contains (k,a,b) then (sum,free)
      else (sum,⟨c,min (shell n a) (shell n b)⟩::free)) (total,[])

def lower (data : Int × List Term) := data.1 + (data.2.map penalty).sum

def data10 := aggregate 10 scale10 margin10 dual10 zeros10
def data11 := aggregate 11 scale11 margin11 dual11 zeros11
def data12 := aggregate 12 scale12 margin12 dual12 zeros12

theorem cert10 : lower data10 = lower10 := by rfl
theorem cert11 : lower data11 = lower11 := by rfl
theorem cert12 : lower data12 = lower12 := by rfl

/-- Arbitrary common denominator d allows averaged and rational counts. -/
def InBounds : List Term → List Int → Int → Prop
  | [], [], _ => True
  | t::ts, x::xs, d => 0 ≤ x ∧ x ≤ d*t.cap ∧ InBounds ts xs d
  | _, _, _ => False

def evaluate : List Term → List Int → Int
  | t::ts, x::xs => t.c*x + evaluate ts xs
  | _, _ => 0

theorem boundTerms (ts : List Term) (xs : List Int) (d : Int)
    (h : InBounds ts xs d) : d*(ts.map penalty).sum ≤ evaluate ts xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [evaluate]
  | cons t ts ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨hx, hcap, ht⟩ := h
      have hh : d * penalty t ≤ t.c*x := by
        by_cases hc : 0 ≤ t.c
        · simpa [penalty, Int.min_eq_left hc] using Int.mul_nonneg hc hx
        · have htc : t.c ≤ 0 := by omega
          have hm := Int.mul_le_mul_of_nonpos_left htc hcap
          simpa [penalty, Int.min_eq_right htc, Int.mul_left_comm] using hm
      simpa [evaluate, Int.mul_add] using Int.add_le_add hh (ih xs ht)

theorem bound (data : Int × List Term) (xs : List Int) (d : Int)
    (h : InBounds data.2 xs d) :
    d*lower data ≤ d*data.1 + evaluate data.2 xs := by
  simpa [lower, Int.mul_add] using Int.add_le_add_left (boundTerms _ _ _ h) (d*data.1)

#print axioms cert10
#print axioms cert11
#print axioms cert12
#print axioms bound
end AJTSplit
