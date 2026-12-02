import Std

set_option autoImplicit false

namespace DegreeFourSlopes.RationalPuncturedJoin

abbrev Point := Int × Int
abbrev Vertex := Fin 12

/-- A coordinate witness for the two punctured pieces joined at their
degree deficits. Vertices 0–4 belong to the punctured clique. -/
def point (v : Vertex) : Point :=
  ([(0, 0), (0, 1), (-1, -1), (-1, -2), (-1, 0),
    (-111, -110), (-111, -146), (-75, -38), (-75, -74),
    (-75, -110), (-39, -2), (-39, -38)] : List Point)[v.val]'(by
      exact v.isLt)

def cliqueVertices : List Vertex := [0, 1, 2, 3, 4]

def cliqueEdges : List (Vertex × Vertex) :=
  cliqueVertices.flatMap fun u =>
    (cliqueVertices.filter fun v => u < v ∧ (u, v) ≠ (3, 4)).map fun v => (u, v)

def bipartiteEdges : List (Vertex × Vertex) :=
  ([5, 6, 10, 11] : List Vertex).flatMap fun u =>
    ([7, 8, 9] : List Vertex).map fun v => (u, v)

def edgeList : List (Vertex × Vertex) :=
  cliqueEdges ++ bipartiteEdges ++ [(5, 6), (3, 10), (4, 11)]

def directions : List Point := [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]

def diff (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

def det (p q : Point) : Int := p.1 * q.2 - p.2 * q.1

def between (p q r : Point) : Bool :=
  if det (diff q p) (diff r p) ≠ 0 then false
  else if p.1 ≠ q.1 then min p.1 q.1 < r.1 && r.1 < max p.1 q.1
  else min p.2 q.2 < r.2 && r.2 < max p.2 q.2

def degree (v : Vertex) : Nat :=
  (edgeList.filter fun (a, b) => a == v || b == v).length

theorem quartic : ∀ v : Vertex, degree v = 4 := by decide +kernel

theorem injective_coordinates : ∀ (u v : Vertex), point u = point v → u = v := by decide +kernel

/-- Check the exact direction and edge-interior predicates on the 24
edges, and check that all five directions are used. -/
theorem verified_drawing :
    edgeList.length = 24 ∧
    edgeList.all (fun (a, b) =>
      directions.any (fun d => det (diff (point b) (point a)) d = 0) &&
      (List.finRange 12).all (fun c => !between (point a) (point b) (point c))) = true ∧
    directions.all (fun d => edgeList.any (fun (a, b) =>
      det (diff (point b) (point a)) d = 0)) = true := by decide +kernel

end DegreeFourSlopes.RationalPuncturedJoin

#print axioms DegreeFourSlopes.RationalPuncturedJoin.quartic
#print axioms DegreeFourSlopes.RationalPuncturedJoin.injective_coordinates
#print axioms DegreeFourSlopes.RationalPuncturedJoin.verified_drawing
