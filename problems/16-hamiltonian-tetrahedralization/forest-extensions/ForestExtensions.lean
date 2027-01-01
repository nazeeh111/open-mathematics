import Std

/-! Arithmetic and the eleven-triangle obstruction.
The vertex order for the latter is b,c,d,e,f,g,h,j,k,m,n.
Bit i of a natural number supplies the color of vertex i. -/
namespace ForestExtensions

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Possible parameter pairs after the preliminary estimates. -/
theorem casesNine {k q : Nat} (hk : 0 < k) (hq : 4 ≤ q)
    (sum : k+q ≤ 10) (ev : (k+q)%2=0) (lower : k ≤ q) :
    (k=1 ∧ q=5) ∨ (k=1 ∧ q=7) ∨ (k=1 ∧ q=9) ∨
    (k=2 ∧ q=4) ∨ (k=2 ∧ q=6) ∨ (k=2 ∧ q=8) ∨
    (k=3 ∧ q=5) ∨ (k=3 ∧ q=7) ∨ (k=4 ∧ q=4) ∨
    (k=4 ∧ q=6) ∨ (k=5 ∧ q=5) := by
  have bound : k ≤ 5 := by omega
  match k with
  | 0 => omega
  | 1 => simp; omega
  | 2 => simp; omega
  | 3 => simp; omega
  | 4 => simp; omega
  | 5 => simp; omega
  | n+6 => omega

/-- Counting low and high incidences. z counts high-high and high-rim edges. -/
theorem orderBound {low high edges inLow k q z : Nat}
    (degree : 2*edges+q=4*(low+high)+k)
    (account : edges+z=inLow+4*high+k)
    (cactus : 2*inLow+3≤3*low) :
    low+high+3+2*z ≤ 5*high+k+q := by omega

theorem oneSpoke {d incoming outgoing : Nat}
    (deg : 5 ≤ d)
    (inc : incoming ≤ 2) (out : outgoing ≤ d - 3) :
    incoming + outgoing < d := by omega

def changes (x : Nat) : List Nat :=
  (List.range 5).filter fun i => x.testBit i != x.testBit ((i+1)%5)

def distance (x y : Nat) : Nat :=
  ((List.range 5).filter fun i => x.testBit i != y.testBit i).length

def nearby : List Nat :=
  [5,10,11,5,5,22,5,9,9,10,11,13,13,10,13,
   18,21,18,18,20,21,22,22,26,9,26,26,20,21,26]

theorem almostAlternating :
    nearby.length = 30 ∧
    (nearby.zipIdx.all fun z =>
      (changes z.1).length == 4 && decide (distance (z.2+1) z.1 ≤ 1)) = true := by decide

abbrev Edge := Nat × Nat

def edges : List Edge :=
  [(0,1),(0,4),(0,5),(0,6),(1,2),(1,7),(2,3),(2,7),(2,8),(3,4),
   (3,8),(4,5),(4,9),(5,6),(5,9),(5,10),(6,7),(6,10),(7,8),
   (7,10),(8,9),(8,10),(9,10)]

/-- The order of the first cycle vertex is separated to handle the
    closing edge explicitly. Edges are undirected. -/
def linked (x y : Nat) : Bool :=
  edges.contains (min x y, max x y)

abbrev circuit (x : Nat) (ys : List Nat) : Prop :=
  2 ≤ ys.length ∧ (x :: ys).Nodup ∧
    (((x :: ys).zip (ys ++ [x])).all fun e => linked e.1 e.2) = true

/-- The elementary two-color criterion, on the graph printed above. -/
def forest (c : Nat → Bool) : Prop :=
  ∀ (x : Nat) (ys : List Nat), circuit x ys →
    ¬ (ys.map c).all (· == c x) = true

/-- For the single pair 03, the colors at b and f agree and the other
    three rim sites have the opposite color. Six facial triangles force
    a monochromatic six-cycle. -/
theorem missing (c : Nat → Bool)
    (same : c 4 = c 0) (one : c 1 = !c 0) (two : c 2 = !c 0) (three : c 3 = !c 0) :
    ¬ forest c := by
  intro h
  have g : c 5 = !c 0 := by
    have a := h 0 [4,5] (by decide)
    cases p : c 0 <;> cases q : c 5 <;> simp_all
  have j : c 7 = c 0 := by
    have a := h 1 [2,7] (by decide)
    cases p : c 0 <;> cases q : c 7 <;> simp_all
  have k : c 8 = c 0 := by
    have a := h 2 [3,8] (by decide)
    cases p : c 0 <;> cases q : c 8 <;> simp_all
  have n : c 10 = !c 0 := by
    have a := h 7 [8,10] (by decide)
    cases p : c 0 <;> cases q : c 10 <;> simp_all
  have h' : c 6 = c 0 := by
    have a := h 5 [6,10] (by decide)
    cases p : c 0 <;> cases q : c 6 <;> simp_all
  have m : c 9 = c 0 := by
    have a := h 5 [9,10] (by decide)
    cases p : c 0 <;> cases q : c 9 <;> simp_all
  exact h 0 [4,9,8,7,6] (by decide) (by simp [same,m,k,j,h'])

#print axioms casesNine
#print axioms orderBound
#print axioms oneSpoke
#print axioms almostAlternating
#print axioms missing

end ForestExtensions
