import Lean

namespace ExtremalPersistence

abbrev Edge := Nat × Nat

def vertices (n : Nat) : List Nat := List.range n

def complete (n : Nat) : List Edge :=
  (vertices n).flatMap fun v => (vertices v).map fun u => (u, v)

def crossPrefix (a b : Nat) : List Edge :=
  let common := min a b
  ((vertices common).flatMap fun i =>
    ((vertices i).map fun j => (i, a + j)) ++
    ((vertices (i + 1)).map fun j => (j, a + i))) ++
  ((vertices (a - common)).flatMap fun i =>
    (vertices common).map fun j => (common + i, a + j)) ++
  ((vertices (b - common)).flatMap fun j =>
    (vertices a).map fun i => (i, a + common + j))

def cliqueEdges (start size : Nat) : List Edge :=
  (complete size).map fun (u, v) => (start + u, start + v)

def finish (n : Nat) (front : List Edge) : List Edge :=
  front ++ (complete n).filter (fun e => !(front.contains e))

def growthEdges (start current : Nat) : List Edge :=
  (vertices current).map fun v => (start + v, start + current)

def witness : List Edge :=
  finish 12 (crossPrefix 5 7 ++ cliqueEdges 5 6 ++ cliqueEdges 0 4 ++ growthEdges 5 6)

def balanced : List Edge :=
  finish 12 (crossPrefix 6 6 ++ cliqueEdges 0 4 ++ cliqueEdges 6 4 ++
    growthEdges 0 4 ++ growthEdges 6 4 ++ growthEdges 0 5)

-- Maintaining vertex labels under edge insertion gives the component partition.
def componentCount (n : Nat) (edges : List Edge) : Nat :=
  let labels := edges.foldl (fun labels (u, v) =>
    let source := labels[u]!
    let target := labels[v]!
    labels.map fun label => if label == source then target else label) (vertices n)
  labels.eraseDups.length

def isCross (a : Nat) (e : Edge) : Bool := e.1 < a && a ≤ e.2

def prefixBetti (a b : Nat) (edges : List Edge) : Nat :=
  edges.length + componentCount (a + b) edges - (a + b)

def joinBetti (a b : Nat) (edges : List Edge) : Nat :=
  let left := edges.filter fun e => e.2 < a
  let right := (edges.filter fun e => a ≤ e.1).map fun e => (e.1 - a, e.2 - a)
  (componentCount a left - 1) * (componentCount b right - 1)

def betti (a b : Nat) (edges : List Edge) : Nat :=
  if edges.length ≤ a * b then prefixBetti a b edges else joinBetti a b edges

def trace (a b : Nat) (order : List Edge) : List Nat :=
  (vertices (order.length + 1)).map fun k => betti a b (order.take k)

-- Grow a saturated clique on either side of the complete bipartite graph.
-- With x and y vertices in the two cliques, a left growth first merges a
-- component, then inserts x-1 remaining edges at the same Betti number.
def saturatedTailMax : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, x, y =>
      if a ≤ x || b ≤ y then 0 else
        max (x * (a - (x + 1)) * (b - y) + saturatedTailMax fuel a b (x + 1) y)
            (y * (a - x) * (b - (y + 1)) + saturatedTailMax fuel a b x (y + 1))

def saturatedTailScore : List Bool → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, _ => 0
  | left :: rest, a, b, x, y =>
      if a ≤ x || b ≤ y then 0 else
        if left then
          x * (a - (x + 1)) * (b - y) + saturatedTailScore rest a b (x + 1) y
        else
          y * (a - x) * (b - (y + 1)) + saturatedTailScore rest a b x (y + 1)

theorem saturatedTailScore_le_max (moves : List Bool) (fuel a b x y : Nat)
    (h : moves.length ≤ fuel) :
    saturatedTailScore moves a b x y ≤ saturatedTailMax fuel a b x y := by
  induction moves generalizing fuel x y with
  | nil =>
    simp [saturatedTailScore]
  | cons left rest ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      have hrest : rest.length ≤ fuel := by simpa using h
      simp only [saturatedTailScore, saturatedTailMax]
      split
      · exact Nat.le_refl _
      · cases left
        · simpa only [Bool.false_eq_true, if_false] using
            (Nat.le_trans (Nat.add_le_add_left (ih fuel x (y + 1) hrest) _)
              (Nat.le_max_right _ _))
        · simpa only [if_true] using
            (Nat.le_trans (Nat.add_le_add_left (ih fuel (x + 1) y hrest) _)
              (Nat.le_max_left _ _))

def capacity (rank : Nat) : Nat := (rank + 1) * (rank + 1) / 4

def balancedPrefixBound (m : Nat) : Nat :=
  (vertices 12).foldl (fun bound rank =>
    if m ≤ capacity rank then max bound (m - rank) else bound) 0

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem witness_edge_permutation :
    (witness.length == (complete 12).length &&
      witness.eraseDups.length == witness.length &&
      witness.all ((complete 12).contains ·)) = true := by decide

theorem balanced_edge_permutation :
    (balanced.length == (complete 12).length &&
      balanced.eraseDups.length == balanced.length &&
      balanced.all ((complete 12).contains ·)) = true := by decide

theorem witness_prefix_is_cross :
    ((witness.take 35).all (isCross 5) &&
      (witness.take 35).length == 35) = true := by decide

theorem witness_scores : (trace 5 7 witness).sum = 520 := by decide

theorem witness_prefix_scores : ((trace 5 7 witness).take 36).sum = 370 := by decide

theorem balanced_greedy_prefix_scores :
    ((trace 6 6 (crossPrefix 6 6)).sum) = 395 := by decide

theorem balanced_prefix_envelope_scores :
    ((vertices 37).map balancedPrefixBound).sum = 395 := by decide

theorem balanced_prefix_pointwise (m : Fin 37) (rank : Fin 12)
    (h : m.val ≤ capacity rank.val) : m.val - rank.val ≤ balancedPrefixBound m.val := by
  have finite : ∀ m : Fin 37, ∀ rank : Fin 12,
      m.val ≤ capacity rank.val → m.val - rank.val ≤ balancedPrefixBound m.val := by
    decide
  exact finite m rank h

theorem balanced_prefix_sum_le (rank : Fin 37 → Fin 12)
    (valid : ∀ m, m.val ≤ capacity (rank m).val) :
    ((List.finRange 37).map (fun m => m.val - (rank m).val)).sum ≤ 395 := by
  have compare (stages : List (Fin 37)) :
      (stages.map (fun m => m.val - (rank m).val)).sum ≤
        (stages.map (fun m => balancedPrefixBound m.val)).sum := by
    induction stages with
    | nil => exact Nat.le_refl _
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (balanced_prefix_pointwise m (rank m) (valid m)) ih
  have total : ((List.finRange 37).map (fun m => balancedPrefixBound m.val)).sum = 395 := by
    decide
  rw [← total]
  exact compare (List.finRange 37)

theorem balanced_tail_scores :
    saturatedTailMax 12 6 6 1 1 = 124 := by decide

theorem witness_tail_scores : ((trace 5 7 witness).drop 36).sum = 150 := by decide

theorem balanced_scores : (trace 6 6 balanced).sum = 519 := by decide

theorem balanced_arithmetic_gap :
    ((vertices 37).map balancedPrefixBound).sum +
      saturatedTailMax 12 6 6 1 1 < (trace 5 7 witness).sum := by
  rw [balanced_prefix_envelope_scores, balanced_tail_scores, witness_scores]
  decide

theorem witness_beats_balanced_model (rank : Fin 37 → Fin 12)
    (valid : ∀ m, m.val ≤ capacity (rank m).val)
    (moves : List Bool) (length_bound : moves.length ≤ 12) :
    ((List.finRange 37).map (fun m => m.val - (rank m).val)).sum +
      saturatedTailScore moves 6 6 1 1 < (trace 5 7 witness).sum := by
  have prefix_bound := balanced_prefix_sum_le rank valid
  have tail := saturatedTailScore_le_max moves 12 6 6 1 1 length_bound
  rw [balanced_tail_scores] at tail
  rw [witness_scores]
  omega

end ExtremalPersistence
