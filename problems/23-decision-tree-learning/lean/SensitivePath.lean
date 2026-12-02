import Std

namespace DecisionTreeLearning.SensitivePath

abbrev Point := Nat → Bool

inductive Tree where
  | leaf (label : Bool)
  | split (bit : Nat) (zero one : Tree)

def Tree.eval (x : Point) : Tree → Bool
  | .leaf y => y
  | .split i l r => if x i then r.eval x else l.eval x

def Tree.path (x : Point) : Tree → List Nat
  | .leaf _ => []
  | .split i l r => i :: (if x i then r.path x else l.path x)

theorem follows_of_agrees (t : Tree) (x y : Point)
    (h : ∀ i ∈ t.path x, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | leaf b => rfl
  | split j l r il ir =>
    have hj := h j (by simp [Tree.path])
    cases hx : x j with
    | false =>
      have hy : y j = false := hj.symm.trans hx
      simpa [Tree.eval, hx, hy] using il (fun i hi => h i (by simp [Tree.path, hx, hi]))
    | true =>
      have hy : y j = true := hj.symm.trans hx
      simpa [Tree.eval, hx, hy] using ir (fun i hi => h i (by simp [Tree.path, hx, hi]))

def flip (z : Point) (i : Nat) : Point := fun j => if j = i then !(z j) else z j

theorem sensitive_on_path (t : Tree) (z : Point) (i : Nat)
    (h : t.eval z ≠ t.eval (flip z i)) : i ∈ t.path z := by
  apply Classical.byContradiction
  intro missing
  apply h
  apply follows_of_agrees
  intro j visited
  have distinct : j ≠ i := fun equal => missing (equal ▸ visited)
  simp [flip, distinct]

/-- A terminal point of the deletion algorithm has exactly its differing
coordinates among the conflicts on its leaf's tested path. -/
theorem endpoint_conflicts (t : Tree) (x z : Point)
    (minimal : ∀ i, x i ≠ z i → t.eval z ≠ t.eval (flip z i)) (i : Nat) :
    (x i ≠ z i) ↔ (i ∈ t.path z ∧ x i ≠ z i) := by
  constructor
  · intro differs
    exact ⟨sensitive_on_path t z i (minimal i differs), differs⟩
  · exact And.right

theorem opposite_hits_anchor (t : Tree) (x z : Point) (opposite : t.eval x ≠ t.eval z) :
    ∃ i ∈ t.path x, x i ≠ z i := by
  apply Classical.byContradiction
  intro none
  apply opposite
  apply follows_of_agrees
  intro i hi
  exact Classical.byContradiction (fun h => none ⟨i, hi, h⟩)

#print axioms endpoint_conflicts
#print axioms opposite_hits_anchor
end DecisionTreeLearning.SensitivePath
