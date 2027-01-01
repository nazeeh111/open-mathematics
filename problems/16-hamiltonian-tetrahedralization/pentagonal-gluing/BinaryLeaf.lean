import Std

/-! The obstruction at an octagonal leaf. Triangle numbers and port
orders follow the binary-tree construction. The path search has no
geometric assumptions and does not discard any unvisited neighbor. -/

namespace BinaryLeaf

def adj (i : Nat) : List Nat :=
  match i with
  | 0 => [1,2,26]
  | 1 => [0,4]
  | 2 => [0,3,6]
  | 3 => [2,4,8]
  | 4 => [1,3,5]
  | 5 => [4,9]
  | 6 => [2,7,10]
  | 7 => [6,8,12]
  | 8 => [3,7,9]
  | 9 => [5,8,13]
  | 10 => [6,11,14]
  | 11 => [10,12,16]
  | 12 => [7,11,13]
  | 13 => [9,12,17]
  | 14 => [10,15,18]
  | 15 => [14,16,20]
  | 16 => [11,15,17]
  | 17 => [13,16,21]
  | 18 => [14,19,22]
  | 19 => [18,20,24]
  | 20 => [15,19,21]
  | 21 => [17,20,25]
  | 22 => [18,23,26]
  | 23 => [22,24]
  | 24 => [19,23,25]
  | 25 => [21,24]
  | 26 => [0,22]
  | _ => []

def allowed : List Nat := [1,7,8,11,16,19,20,26]

def bit (i : Nat) : Nat := 1 <<< i

def full : Nat := (1 <<< 27) - 1

def permitted (left visited : Nat) : Bool :=
  left > 1 || (left == 1 && allowed.any fun i => full - visited == bit i)

/-- All simple continuations that end at 23 satisfy the mask test. -/
def explore : Nat → Nat → Nat → Bool
  | 0, i, _ => i != 23
  | n+1, i, v =>
    if i == 23 then permitted (n+1) v
    else (adj i).all fun j =>
      v &&& bit j != 0 || explore n j (v ||| bit j)

inductive Path : Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (n v : Nat) : Path n 23 v n v
  | step {n i j v m u : Nat} :
      i ≠ 23 → j ∈ adj i → v &&& bit j = 0 →
      Path n j (v ||| bit j) m u → Path (n+1) i v m u

theorem invariant {n i v m u : Nat} (path : Path n i v m u)
    (ok : explore n i v = true) : permitted m u = true := by
  induction path with
  | stop n v =>
    cases n with
    | zero => simp [explore] at ok
    | succ k => simpa [explore] using ok
  | @step n i j v m u ne h fresh next ih =>
    simp only [explore, beq_iff_eq, ne, ↓reduceIte, List.all_eq_true] at ok
    exact ih (by simpa [fresh] using ok j h)

/-! Sign tests on the 18 printed points. The labels are p, b, the eight g's
and the eight r's, in that order. The apex is 10. -/

abbrev Point := Int × Int × Int

def site : Nat → Point
  | 0 => (-321, -119, 471)
  | 1 => (173, 0, 173)
  | 2 => (-381, 277, 471)
  | 3 => (108, 418, 471)
  | 4 => (-26, 104, 453)
  | 5 => (118, 60, 329)
  | 6 => (117, 58, 328)
  | 7 => (-114, -111, 340)
  | 8 => (-8, -113, 200)
  | 9 => (-174, -126, 215)
  | 10 => (0, 0, 0)
  | 11 => (130, 400, 421)
  | 12 => (103, 254, 450)
  | 13 => (103, 239, 444)
  | 14 => (166, 4, 192)
  | 15 => (32, -45, 297)
  | 16 => (28, -50, 292)
  | 17 => (37, -115, 121)
  | _ => (0,0,0)

def tri : Nat → List Nat
  | 0 => [0,2,3]
  | 1 => [2,3,11]
  | 2 => [0,3,4]
  | 3 => [3,4,12]
  | 4 => [3,11,12]
  | 5 => [1,11,12]
  | 6 => [0,4,5]
  | 7 => [4,5,13]
  | 8 => [4,12,13]
  | 9 => [1,12,13]
  | 10 => [0,5,6]
  | 11 => [5,6,14]
  | 12 => [5,13,14]
  | 13 => [1,13,14]
  | 14 => [0,6,7]
  | 15 => [6,7,15]
  | 16 => [6,14,15]
  | 17 => [1,14,15]
  | 18 => [0,7,8]
  | 19 => [7,8,16]
  | 20 => [7,15,16]
  | 21 => [1,15,16]
  | 22 => [0,8,9]
  | 23 => [8,9,17]
  | 24 => [8,16,17]
  | 25 => [1,16,17]
  | 26 => [0,9,2]
  | _ => []

def rim := [1,11,2,9,17,1]

def sub (u v : Point) : Point :=
  (u.1-v.1, u.2.1-v.2.1, u.2.2-v.2.2)

def det (a b c d : Nat) : Int :=
  let (i,j,k) := sub (site b) (site a)
  let (l,m,n) := sub (site c) (site a)
  let (r,s,t) := sub (site d) (site a)
  i*(m*t-n*s) - j*(l*t-n*r) + k*(l*s-m*r)

def onSide (a b c : Nat) : Bool :=
  let tests := ((List.range 18).filter fun i =>
    i != a && i != b && i != c).map fun i => det a b c i
  tests.all (fun d => d > 0) || tests.all (fun d => d < 0)

def supports : Bool :=
  ((List.range 27).all fun i =>
    match tri i with
    | [a,b,c] => onSide a b c
    | _ => false) &&
  ((rim.zip rim.tail).all fun z => onSide 10 z.1 z.2)

def common (i j : Nat) : List Nat :=
  (tri i).filter fun k => (tri j).contains k

def incident (a b : Nat) : List Nat :=
  (List.range 27).filter fun i => (tri i).contains a && (tri i).contains b

def consistent : Bool :=
  (List.range 27).all fun i =>
    adj i == ((List.range 27).filter fun j => (common i j).length == 2)

def flippable (i j : Nat) : Bool :=
  let tips := fun i j => (tri i).filter fun k => !(tri j).contains k
  match common i j, tips i j, tips j i with
  | [a,b], [c], [d] =>
    let vals := [det c d 10 a, det c d a b, det c d b 10]
    vals.all (fun v => v > 0) || vals.all (fun v => v < 0)
  | _, _, _ => false

def neighbors : List (Nat × Nat) :=
  (List.range 27).flatMap fun i =>
    ((adj i).filter fun j => i < j).map fun j => (i,j)

def tests : Bool :=
  allowed.all fun i => (adj i).all fun j => !(flippable i j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem facets : supports = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem faceGraph : consistent = true ∧ incident 1 11 = [5] ∧ incident 9 17 = [23] := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem blocked : tests = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem counts :
    neighbors.length = 38 ∧
    (neighbors.filter fun e => flippable e.1 e.2).length = 15 ∧
    (neighbors.filter fun e => allowed.contains e.1 || allowed.contains e.2).length = 19 := by
  decide

#print axioms facets
#print axioms faceGraph
#print axioms blocked
#print axioms counts

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem exhaustive : explore 26 5 (bit 5) = true := by decide

theorem necessary {m u : Nat} (path : Path 26 5 (bit 5) m u) (short : m ≤ 1) :
    m = 1 ∧ ∃ i ∈ allowed, full - u = bit i := by
  have ok := invariant path exhaustive
  have notLong : ¬ m > 1 := by omega
  simpa [permitted, notLong] using ok

#print axioms exhaustive
#print axioms necessary
/-- Any simple path ending at the owner of port 3 after missing at most one
cell must miss exactly one, with every incident side blocked. -/
theorem conclusion {m u : Nat} (path : Path 26 5 (bit 5) m u) (short : m ≤ 1) :
    m = 1 ∧ ∃ i ∈ allowed, full - u = bit i ∧
      ∀ j ∈ adj i, flippable i j = false := by
  obtain ⟨h, i, hi, hu⟩ := necessary path short
  refine ⟨h, i, hi, hu, ?_⟩
  have check := blocked
  simp only [tests, List.all_eq_true] at check
  intro j hj
  simpa using check i hi j hj

#print axioms conclusion

end BinaryLeaf
