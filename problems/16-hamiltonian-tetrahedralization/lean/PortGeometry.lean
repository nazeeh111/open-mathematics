import Std

/-!
Exact finite checks for the six-contact example.
For labels 0 through 8 the coordinates are (X/h,Y/h,1/h).
Label 9 is the origin. All determinants use homogeneous integer rows.
-/
namespace DiskExample
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

def q : Nat → Int × Int × Int
  | 0 => (-1,130,411)
  | 1 => (0,124,383)
  | 2 => (147,0,513)
  | 3 => (0,147,513)
  | 4 => (-56,-9,206)
  | 5 => (21,27,1)
  | 6 => (55,21,129)
  | 7 => (-118,-88,513)
  | 8 => (-73,-37,246)
  | _ => (0,0,1)

def area (i j k : Nat) : Int :=
  let (a,b,_) := q i
  let (c,d,_) := q j
  let (e,f,_) := q k
  (c-a)*(f-b) - (d-b)*(e-a)

def ht (i : Nat) := (q i).2.2

def det (i j k l : Nat) : Int :=
  if l = 9 then area i j k
  else if k = 9 then -area i j l
  else if j = 9 then area i k l
  else if i = 9 then -area j k l
  else (ht l - ht i)*area i j k - (ht k - ht i)*area i j l +
       (ht j - ht i)*area i k l

def labels := List.range 10

def following (i : Nat) : List Nat := labels.drop (i+1)

def generalPosition : Bool :=
  labels.all fun i =>
    decide (0 < ht i) && (following i).all fun j =>
      (following j).all fun k =>
        (following k).all fun l => det i j k l != 0

def support (i j k : Nat) : Bool :=
  let rest := labels.filter (fun x => x != i && x != j && x != k)
  (rest.all fun x => decide (det i j k x > 0)) ||
  (rest.all fun x => decide (det i j k x < 0))

def boundary : List (List Nat) :=
  [[0,1,2],[0,1,4],[0,2,3],[0,3,4],[1,2,6],[1,4,5],[1,5,6],[2,3,9],
   [2,6,7],[2,7,9],[3,4,8],[3,7,8],[3,7,9],[4,5,8],[5,6,7],[5,7,8]]

def boundaryTest : Bool :=
  labels.all fun i => (following i).all fun j =>
    (following j).all fun k => support i j k == boundary.contains [i,j,k]

theorem gp : generalPosition = true := by decide +kernel

theorem supports : boundaryTest = true := by decide +kernel

/-- At a convex corner, the other possible neighbors must lie
strictly inside its two incident half-planes. -/
def possible (pool : List Nat) (a v b : Nat) : List Nat :=
  pool.filter fun u => u != a && u != b && u != v &&
    decide (area a v u > 0) && decide (area v b u > 0)

def outer := List.range 9
def core : List Nat := [0,1,4,5,6,8]

theorem firstCorners :
    area 0 3 8 > 0 ∧ area 8 7 6 > 0 ∧ area 6 2 0 > 0 ∧
    possible outer 0 3 8 = [4] ∧
    possible outer 8 7 6 = [5] ∧
    possible outer 6 2 0 = [1] := by decide +kernel

theorem lastCorners :
    area 1 0 4 > 0 ∧ area 4 8 5 > 0 ∧ area 5 6 1 > 0 ∧
    possible core 1 0 4 = [] ∧
    possible core 4 8 5 = [] ∧
    possible core 5 6 1 = [] := by decide +kernel

/-- If an alternative corner splits off a cell owning two active
contacts, the cell behind it cannot have two selected faces. -/
theorem cornerDegree (e f : Nat) (hf : f ≤ 1) (a : 1+1+e = 2)
    (b : e+f = 2) : False := by omega

/-- The three outer pairs have binary decisions i,j,k. A one means
that the two cells continue separately into the middle. -/
theorem centerDegree (i j k u v w : Nat) (hi : i ≤ 1) (hj : j ≤ 1)
    (hk : k ≤ 1) (a : i + j + u = 2) (b : j + k + v = 2)
    (c : k + i + w = 2) (d : u + v + w = 2) :
    (i = 0 ∧ j = 1 ∧ k = 1 ∧ u = 1 ∧ v = 0 ∧ w = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 1 ∧ u = 1 ∧ v = 1 ∧ w = 0) ∨
    (i = 1 ∧ j = 1 ∧ k = 0 ∧ u = 0 ∧ v = 1 ∧ w = 1) := by omega

def circuit : List (List Nat) :=
  [[0,1,2,3],[0,1,3,5],[1,3,5,6],[3,5,6,9],[0,3,5,9],[0,5,8,9],
   [0,1,5,8],[1,4,5,8],[0,1,4,8],[0,3,4,8],[0,3,8,9],[3,7,8,9],
   [5,7,8,9],[5,6,7,9],[2,6,7,9],[2,3,6,9],[1,2,3,6]]

def tri (t : List Nat) : List (List Nat) := t.map (fun x => t.erase x)
def isTet : List Nat → Bool
  | [a,b,c,d] => decide (a < b ∧ b < c ∧ c < d ∧ d < 10) && det a b c d != 0
  | _ => false

def faceSide (t f : List Nat) : Int :=
  match f with
  | [a,b,c] => det a b c ((t.filter fun x => !(f.contains x)).headD 10)
  | _ => 0

def paired (C : List (List Nat)) (f : List Nat) : Bool :=
  let uses := C.filter fun t => f.all (fun x => t.contains x)
  match uses with
  | [_] => boundary.contains f
  | [a,b] => !(boundary.contains f) && decide (faceSide a f * faceSide b f < 0)
  | _ => false

def circuitTest (C : List (List Nat)) : Bool :=
  C.all isTet && decide C.Nodup &&
  (boundary ++ C.flatMap tri).all (paired C) &&
  (C.zip (C.drop 1 ++ C.take 1)).all fun (s,t) =>
    (s.filter fun x => t.contains x).length == 3

def oldPorts : List (List Nat) :=
  [[0,3,9],[3,8,9],[7,8,9],[6,7,9],[2,6,9],[0,2,9]]

theorem cycleIncidence : circuitTest circuit = true := by decide +kernel

theorem fiveRetained :
    oldPorts.filter (fun f => (circuit.flatMap tri).contains f) =
      oldPorts.take 5 := by decide +kernel

#print axioms gp
#print axioms supports
#print axioms firstCorners
#print axioms lastCorners
#print axioms cornerDegree
#print axioms centerDegree
#print axioms cycleIncidence
#print axioms fiveRetained
end DiskExample
