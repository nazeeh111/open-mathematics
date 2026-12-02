import Std

set_option autoImplicit false

namespace DegreeFourSlopes.PentagonSearch

/-- Integer coefficients of a + bφ, where φ² = φ + 1. -/
structure Quad where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zero : Quad := ⟨0, 0⟩
def one : Quad := ⟨1, 0⟩
def phi : Quad := ⟨0, 1⟩
def add (x y : Quad) : Quad := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Quad) : Quad := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Quad) : Quad :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

def sign (x : Quad) : Int :=
  let rational := 2 * x.a + x.b
  let radical := x.b
  if rational ≥ 0 && radical ≥ 0 then
    if rational = 0 && radical = 0 then 0 else 1
  else if rational ≤ 0 && radical ≤ 0 then -1
  else if rational * rational > 5 * radical * radical then
    if rational > 0 then 1 else -1
  else if radical > 0 then 1 else -1

abbrev Point := Quad × Quad

def addPoint (p q : Point) : Point := (add p.1 q.1, add p.2 q.2)
def subPoint (p q : Point) : Point := (sub p.1 q.1, sub p.2 q.2)
def scale (t : Quad) (p : Point) : Point := (mul t p.1, mul t p.2)
def det (p q : Point) : Quad := sub (mul p.1 q.2) (mul p.2 q.1)

def palette : List Point :=
  [(one, zero), (zero, one), (⟨-1, 0⟩, phi), (⟨0, -1⟩, phi), (⟨0, -1⟩, one)]

def origin : Point := (zero, zero)
def seed : Point := (one, zero)

def inverseUnit (x : Quad) : Quad :=
  let norm := x.a * x.a + x.a * x.b - x.b * x.b
  ⟨norm * (x.a + x.b), -norm * x.b⟩

def directionPairs : List (Point × Point) :=
  palette.flatMap fun d => (palette.filter (· ≠ d)).map fun e => (d, e)

def intersections (p q : Point) : List Point :=
  directionPairs.map fun (d, e) =>
    addPoint p (scale (mul (det (subPoint q p) e) (inverseUnit (det d e))) d)

def allowed (p q : Point) : Bool :=
  palette.any fun d => det (subPoint q p) d = zero

def between (p q r : Point) : Bool :=
  let displacement := subPoint q p
  if det displacement (subPoint r p) ≠ zero then false
  else if displacement.1 ≠ zero then sign (sub r.1 p.1) * sign (sub r.1 q.1) < 0
  else sign (sub r.2 p.2) * sign (sub r.2 q.2) < 0

/-- Lexicographic order on the four integer coefficients of a point. -/
def pointLess (p q : Point) : Bool :=
  if p.1.a ≠ q.1.a then p.1.a < q.1.a
  else if p.1.b ≠ q.1.b then p.1.b < q.1.b
  else if p.2.a ≠ q.2.a then p.2.a < q.2.a
  else p.2.b < q.2.b

def pairs (points : List Point) : List (Point × Point) :=
  points.flatMap fun p => (points.filter (pointLess p)).map fun q => (p, q)

/-- A new vertex is distinct from every placed vertex, has allowable edges to
all its earlier neighbors, and leaves all old and new edge interiors clear. -/
def extendable (p : Point) (placed neighbors : List Point) (edges : List (Point × Point)) :
    Bool :=
  !placed.contains p &&
  neighbors.all (allowed p) &&
  edges.all (fun (u, v) => !between u v p) &&
  neighbors.all (fun u => placed.all (fun v => !between p u v))

def crossEdges (left right : List Point) : List (Point × Point) :=
  left.flatMap fun u => right.map fun v => (u, v)

def anchors : List Point := [origin, seed]
def firstEdge : List (Point × Point) := [(origin, seed)]

def common : List Point :=
  (intersections origin seed).filter fun p => extendable p anchors anchors firstEdge

def tripleCompatible (p q r : Point) : Bool :=
  [p, q, r].all fun u => anchors.all fun v => [p, q, r].all fun w => !between u v w

def compatibleTriples : List (Point × Point × Point) :=
  (pairs common).flatMap fun (p, q) =>
    (common.filter fun r => pointLess q r && tripleCompatible p q r).map fun r => (p, q, r)

def completes (p q r : Point) : Bool :=
  let triple := [p, q, r]
  let placed := anchors ++ triple
  let edges := firstEdge ++ crossEdges anchors triple
  let candidates := (pairs triple).flatMap fun (u, v) => intersections u v
  let legal := (candidates.filter (fun a => extendable a placed triple edges)).eraseDups
  (pairs legal).any fun (a, b) =>
    allowed a b &&
    placed.all (fun c => !between a b c) &&
    triple.all (fun c => !between a c b && !between b c a)

def hasPentagonDrawing : Bool := compatibleTriples.any fun (p, q, r) => completes p q r

theorem directionsHaveUnitDeterminants :
    directionPairs.all (fun (d, e) => mul (det d e) (inverseUnit (det d e)) = one) =
      true := by decide

theorem normalizedSearchExhausted : hasPentagonDrawing = false := by native_decide

def witnessPoints : List Point :=
  [origin, seed, (⟨-1, 1⟩, ⟨-2, 1⟩), (⟨-1, 1⟩, ⟨-1, 1⟩),
   (⟨0, -1⟩, phi), (⟨-2, 0⟩, ⟨-1, 2⟩), (⟨-1, 0⟩, ⟨-1, 2⟩),
   (⟨5, 0⟩, zero), (⟨6, 0⟩, zero), (⟨5, -1⟩, ⟨1, 1⟩),
   (⟨5, -1⟩, phi), (⟨5, 0⟩, phi)]

def witnessEdges : List (Nat × Nat) :=
  [(0, 1), (5, 6)] ++
  ([0, 1, 5, 6].flatMap fun u => [2, 3, 4].map fun v => (u, v)) ++
  ([7, 8, 9, 10, 11].flatMap fun u => ((List.range 12).drop (u + 1)).map fun v => (u, v))

def witnessValid : Bool :=
  let six := palette ++ [(one, one)]
  let edges := witnessEdges.map fun (u, v) =>
    (witnessPoints[u]?.getD origin, witnessPoints[v]?.getD origin)
  witnessPoints.eraseDups.length == 12 &&
  witnessEdges.length == 24 &&
  witnessEdges.all (fun (u, v) => u < 12 && v < 12) &&
  six.all (fun d => edges.any (fun (u, v) => det (subPoint v u) d = zero)) &&
  edges.all (fun (u, v) =>
    ((six.filter (fun d => det (subPoint v u) d = zero)).length == 1) &&
    witnessPoints.all (fun w => !between u v w))

theorem exactCoordinateWitness : witnessValid = true := by decide +kernel

end DegreeFourSlopes.PentagonSearch

#print axioms DegreeFourSlopes.PentagonSearch.directionsHaveUnitDeterminants
#print axioms DegreeFourSlopes.PentagonSearch.normalizedSearchExhausted

#print axioms DegreeFourSlopes.PentagonSearch.exactCoordinateWitness
