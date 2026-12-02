import PentagonSearch

set_option autoImplicit false

namespace DegreeFourSlopes.PuncturedPentagon

open PentagonSearch

/-- Once the three middle vertices are fixed, candidates for each remaining
vertex come from intersections of lines through pairs of its neighbors.
Each candidate already clears all edges present in that partial drawing. -/
def legalExtensions (p q r : Point) : List Point :=
  let triple := [p, q, r]
  let placed := anchors ++ triple
  let edges := firstEdge ++ crossEdges anchors triple
  let candidates := (pairs triple).flatMap fun (u, v) => intersections u v
  (candidates.filter (fun a => extendable a placed triple edges)).eraseDups

/-- The last two vertices are nonadjacent in the punctured graph. The only
remaining checks are whether one blocks an edge from the other to a middle
vertex. In particular, their connecting segment has no slope requirement. -/
def crossClear (p q r a b : Point) : Bool :=
  [p, q, r].all (fun c => !between a c b && !between b c a)

def compatiblePairs : List (Point × Point × Point × Point × Point) :=
  compatibleTriples.flatMap fun (p, q, r) =>
    (pairs (legalExtensions p q r)).map fun (a, b) => (p, q, r, a, b)

def hasPuncturedDrawing : Bool :=
  compatiblePairs.any fun (p, q, r, a, b) => crossClear p q r a b

/-- No candidate survives the normalized pentagon search. The geometric
coverage of candidate intersections and normalization is separate. -/
theorem normalizedPuncturedSearchExhausted : hasPuncturedDrawing = false := by decide +kernel

end DegreeFourSlopes.PuncturedPentagon

#print axioms DegreeFourSlopes.PuncturedPentagon.normalizedPuncturedSearchExhausted
