import Std

/-!
Supporting checks for "Counting disjoint paths to find decreasing
reversals in tournaments". All finite calculations use kernel reduction.
The list inequalities apply to any input, prior to instantiating the
combinatorial decompositions from the paper.
-/
namespace Adam.Joins

/-- The two ways of splitting a nonsingleton path. -/
def excess (a b : Int) := b*a - a*(a-1)

theorem oneSquare (a b : Int) :
    excess a b + excess b a + (a-b)^2 = a+b := by
  unfold excess
  grind

theorem summedSquares (xs : List (Int × Int)) :
    (xs.map fun t => excess t.1 t.2 + excess t.2 t.1).sum +
    (xs.map fun t => (t.1 - t.2)^2).sum =
    (xs.map fun t => t.1+t.2).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have h := oneSquare t.1 t.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Finite lists with a uniform ceiling on the number of inverse joins. -/
theorem inverseAverage (J c l k : Nat) (h : 2*(J+l) ≤ k*(k+1)) :
    2*(J-c+l) ≤ k*(k+1) := by omega

theorem threshold (m k a b : Nat) (hk : 0 < k)
    (ratio : 2*(m-k+1)*a ≤ (k+1)*b) (size : 3*k ≤ 2*m+1) : a ≤ b := by
  have h : k+1 ≤ 2*(m-k+1) := by omega
  have hh := Nat.le_trans (Nat.mul_le_mul_right a h) ratio
  exact Nat.le_of_mul_le_mul_left hh (by omega)

/-- Coefficients of the comparison between two lengths in the exterior. -/
theorem threeAndFour (l j w k : Nat) (h : l+j+w ≤ k) :
    (2*l+j)^2 ≤ j^2 + 4*l*k + 4*l*w := by
  have z := Nat.mul_le_mul_left (4*l) h
  grind

theorem singletonBudget (d : Int) (hd : 3 ≤ d) :
    4*((d+1)*(d+8)+(d-1)*(d+4)) ≤ (5*d+4)*(3*d+4) := by
  have h : 0 ≤ d*(7*d-16) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- The comparison of coefficients at two adjacent indices in section 5.
Fractions are kept as numerator/denominator, and the zero part of
the positive part in lambda uses natural-number subtraction. -/
def multiplier (h i : Nat) : Nat × Nat :=
  if i < 2 || h < 2*i then (0,1)
  else if h = 16 && i = 6 then (5,24)
  else (107*(i-1)-30*h,60*(i-1))

def test (h k : Nat) : Bool :=
  let m := (9*h+15)/16
  let r := h-2*k
  let (a,b) := multiplier h k
  let (u,v) := multiplier h (k+1)
  let num := (4*k-h)^2
  let D := 4*k*k*b
  let G := v*k*k
  let B := G-u*r*r
  decide (0 < b ∧ 0 < v ∧ 0 < k ∧ k ≤ m ∧ 7*G ≤ 10*B ∧
     a*r ≤ a*num ∧ 5*a*(num-r) ≤ 4*D ∧
     (k+1)*(D-a*(num-r))*G < 2*(m-k+1)*B*D)

def small : List (Nat × Nat) :=
  (List.range 15).flatMap fun i =>
    let k := i+1
    (List.range (107*k/30 - 2*k + 1)).map fun j => (2*k+j,k)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem allSmall : small.length = 195 ∧ small.all (fun p => test p.1 p.2) = true := by
  decide +kernel

/-- The endpoint comparison, with all counts taken on the same list. -/
inductive Color where
  | D | B | A | C
  deriving DecidableEq

open Color

def bit (p : Bool) : Nat := if p then 1 else 0

def nonreturn (a : Color) := bit (a != B)

def lostAt (a b : Color) := bit ((a == B || a == C) && (b == B || b == D))
def madeAt (a b : Color) := bit ((a == A || a == C) && (b == A || b == D))

def charge (a b : Color) (i : Fin 3) :=
  if i.val = 0 then nonreturn a + nonreturn b
  else if i.val = 1 then bit (a == D || a == A) + nonreturn b + bit (b == A)
  else nonreturn a + bit (a == A) + bit (b == C || b == A)

theorem comparePair (a b : Color) (i : Fin 3) :
    1 + madeAt a b ≤ lostAt a b + charge a b i := by
  cases a <;> cases b <;> decide +revert

theorem compareList (xs : List (Color × Color)) (i : Fin 3) :
    xs.length + (xs.map fun t => madeAt t.1 t.2).sum ≤
    (xs.map fun t => lostAt t.1 t.2).sum +
    (xs.map fun t => charge t.1 t.2 i).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := comparePair a.1 a.2 i
    simp only [List.map_cons, List.length_cons, List.sum_cons]
    omega

theorem strictLoss (xs : List (Color × Color)) (i : Fin 3)
    (h : (xs.map fun t => charge t.1 t.2 i).sum < xs.length)
    (unchanged : Nat) :
    unchanged + (xs.map fun t => madeAt t.1 t.2).sum <
    unchanged + (xs.map fun t => lostAt t.1 t.2).sum := by
  have := compareList xs i
  omega

def rows : List Nat := [50734, 50912, 50506, 50578, 50503, 50460,
    50473, 50549, 27139, 26876, 62208, 13567,
    9215, 33023, 47104, 6912]
def base : List Nat := [139, 714, 3373, 15331, 66476, 263142,
    938432, 2964330, 8113396, 18701179, 34830460, 49121760,
    46658465, 22500429]
def lost : List Nat := [6, 44, 236, 1251, 6202, 27406,
    106151, 359819, 1050255, 2573519, 5086987, 7606726,
    7684424, 4007587]
def made : List Nat := [2, 14, 92, 511, 2376, 10285,
    39704, 133621, 385957, 931839, 1813417, 2677086,
    2669950, 1344961]

def wins (x y : Nat) : Bool := (rows[x]?.getD 0).testBit y

def group := List.range 8
def rest := List.range 14 |>.map fun v => if v < 8 then v else v + 2
def outsiders := (List.range 6).map (· + 10)

def oriented (i j : Nat) :=
  if i = j then !(wins i j) else wins i j != wins j i

def form := (List.range 16).all fun i => (List.range 16).all (oriented i)

def shortcuts := rest.filter fun v => wins 8 v && !(wins 9 v)
def returns := group.filter fun v => !(wins 8 v) && wins 9 v
def uniform := outsiders.all fun v => group.all fun w => wins v w == wins v 0

def outDeg (v : Nat) := (group.filter (wins v)).length
def inDeg (v : Nat) := (group.filter (fun u => wins u v)).length

set_option maxHeartbeats 1000000 in
theorem exampleShape : rows.length = 16 ∧ form = true ∧ wins 8 9 = true ∧
    uniform = true ∧ shortcuts = [0,1] ∧ returns = [2,3,4,5,6,7] ∧
    shortcuts.map inDeg = [3,4] ∧ shortcuts.map outDeg = [4,3] ∧
    2*(20/4 + 20/5 : Nat) = 18 ∧ (18 : Nat) < 20 := by
  decide +kernel

/-- These checks concern the explicit counts. The C++ and Python code
    independently reconstructs the counts from the rows. -/
theorem exampleNumbers :
    base.length = 14 ∧ lost.length = 14 ∧ made.length = 14 ∧
    base.sum = 184177626 ∧ lost.sum = 28510613 ∧ made.sum = 10009815 ∧
    base.sum - lost.sum + made.sum = 165676828 ∧
    (List.range 14).all (fun k => decide ((made.drop k).sum < (lost.drop k).sum)) = true ∧
    (made.zip lost).all (fun t => decide (t.1 < t.2)) = true := by
  decide +kernel

end Adam.Joins

#print axioms Adam.Joins.oneSquare
#print axioms Adam.Joins.summedSquares
#print axioms Adam.Joins.inverseAverage
#print axioms Adam.Joins.threshold
#print axioms Adam.Joins.threeAndFour
#print axioms Adam.Joins.singletonBudget
#print axioms Adam.Joins.allSmall
#print axioms Adam.Joins.comparePair
#print axioms Adam.Joins.compareList
#print axioms Adam.Joins.strictLoss
#print axioms Adam.Joins.exampleShape
#print axioms Adam.Joins.exampleNumbers
