import FlagHomology

/-!
Beers–Botnan, SoCG 2025, Definition 13, equation (5), Theorem 31.
The indices here start at zero, so their odd-numbered vertices have even
indices. The lists are built from those prescriptions, not from the scores.
-/

namespace FlagPersistence

/-- Every edge exactly once. The lists use increasing orientations. -/
def Edgewise (order : List Edge) : Prop := order.Perm edges

def partA (a : ℕ) : List Vertex :=
  vertices.filter fun i => i.val % 2 == 0 && i.val < 2 * a

def partB (a : ℕ) : List Vertex :=
  vertices.filter fun i => !(partA a).contains i

def cross (a : ℕ) : List Edge :=
  edges.filter fun e => (partA a).contains e.1 != (partA a).contains e.2

/-- Extend the first x vertices of a part to a clique on the first y.
The larger endpoint comes first in the sort key, so we complete each
new vertex before moving to the next. -/
def grow (part : List Vertex) (x y : ℕ) : List Edge :=
  edges.filter fun e =>
    (part.take y).contains e.1 && (part.take y).contains e.2 && !(part.take x).contains e.2

def j : ℕ := (3 * 12 - 2) / 8

/-- Theorem 31 at n = 12 prescribes the stages through m = binom(11,2)+1.
The tuple sequence is (1,1), (4,4), (5,5), with left growth before right. -/
def sectionSevenPrefix : List Edge :=
  cross 6 ++ grow (partA 6) 1 j ++ grow (partB 6) 1 j ++
    grow (partA 6) j 5 ++ grow (partB 6) j 5

def sectionSeven : List Edge :=
  sectionSevenPrefix ++ (grow (partA 6) 5 6 ++ grow (partB 6) 5 6)

/-- An alternative filtration through K_{5,7}. -/
def competitor : List Edge :=
  cross 5 ++ grow (partB 5) 1 6 ++ grow (partA 5) 1 4 ++
    grow (partB 5) 6 7 ++ grow (partA 5) 4 5

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem orders_valid :
    Edgewise sectionSeven ∧ Edgewise competitor ∧ edges.Nodup ∧
    edges.length = 66 ∧ sectionSevenPrefix.length = 56 ∧
    (cross 6).length = 36 ∧ (cross 5).length = 35 ∧ j = 4 := by
  unfold Edgewise
  decide +kernel

/-- The vertices adjacent in the first m steps are exactly the edges
inserted in that prefix. -/
def graphOf (order : List Edge) := order.foldl insertEdge 0

theorem has_graphOf (order : List Edge) (e : Edge) :
    hasEdge (graphOf order) e = true ↔ e ∈ order := by
  induction order using List.reverseRecOn with
  | nil => simp [graphOf, hasEdge]
  | append_singleton xs x ih =>
    have h : graphOf (xs ++ [x]) = insertEdge (graphOf xs) x := by
      simp [graphOf]
    simp only [h, has_insert, Bool.or_eq_true, ih, List.mem_append, List.mem_singleton,
      decide_eq_true_eq]
    exact or_congr Iff.rfl eq_comm

end FlagPersistence
