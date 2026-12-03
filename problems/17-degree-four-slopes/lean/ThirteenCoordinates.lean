import Std

set_option autoImplicit false

namespace DegreeFourSlopes.ThirteenCoordinates

abbrev Point := Int × Int
abbrev Edge := Nat × Nat

def allowed (p q : Point) : Bool :=
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  dx == 0 || dy == 0 || dy == dx || dy == 2 * dx || dy == 3 * dx

/-- A third point is clear if it is off the chord line or strictly
outside the segment. An endpoint is also allowed in the point list. -/
def clear (p q r : Point) : Bool :=
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  let x := r.1 - p.1
  let y := r.2 - p.2
  x * dy != y * dx || x * (x - dx) + y * (y - dy) > 0 || r == p || r == q

/-- The replay driver supplies each graph and its integer placement from
the JSONL fixture. This checks the coordinate witness in the common palette. -/
def valid (points : List Point) (edges : List Edge) : Bool :=
  points.length == 13 && points.eraseDups.length == 13 && edges.length == 26 &&
  edges.all fun (u, v) =>
    u != v && u < 13 && v < 13 &&
    let p := points[u]?.getD (0, 0)
    let q := points[v]?.getD (0, 0)
    allowed p q && points.all (clear p q)

end DegreeFourSlopes.ThirteenCoordinates
