import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A six-coordinate monotone gate and its exact cells

Bit numbers in the paper are one more than their Lean indices.
Each input is the set of its one positions. The first component of an
interval is its minimum support and the second component is its maximum.
-/

open Finset
namespace Direct.Six
set_option maxHeartbeats 5000000

abbrev Bit := Fin 6
abbrev Word := Finset Bit
abbrev Cell := Word × Word

def facets : Finset Word :=
  {{0,1,2},{0,1,3},{0,2,4},{0,3,5},{0,4,5},
   {1,2,5},{1,3,4},{1,4,5},{2,3,4},{2,3,5}}

def gate (x : Word) : Bool := !(decide (∃ z ∈ facets, x ⊆ z))

theorem increasing : Monotone gate := by
  intro x y sub
  apply Bool.le_iff_imp.mpr
  simp only [gate,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro h ⟨z,hz,lt⟩
  exact h ⟨z,hz,Subset.trans sub lt⟩

theorem symmetric : ∀ x : Word, gate xᶜ = !gate x := by decide +kernel

theorem sizes : ∀ x : Word, (gate x = false → x.card ≤ 3) ∧
    (gate x = true → 3 ≤ x.card) := by decide +kernel

theorem one_pin : ∀ i : Bit, gate (univ.erase i) = true ∧ gate {i} = false := by
  decide +kernel

theorem two_pins : ∀ i j : Bit, i ≠ j →
    (∃ x : Word, x.card = 2 ∧ i ∉ x ∧ j ∉ x ∧ gate x = false ∧
      ∀ z ∈ facets, x ⊆ z → i ∈ z ∨ j ∈ z) := by decide +kernel

def intervals : List Cell :=
  [(∅,{0,1,2}), ({3},{0,1,3}), ({4},{0,2,4}), ({1,4},{1,3,4}),
   ({3,4},{2,3,4}), ({5},{0,3,5}), ({4,5},{0,4,5}), ({1,5},{1,4,5}),
   ({2,5},{1,2,5}), ({2,3},{2,3,5})]

def cells : List Cell :=
  intervals ++ intervals.map (fun c => (c.2ᶜ, c.1ᶜ))

def contains (c : Cell) (x : Word) : Bool := decide (c.1 ⊆ x ∧ x ⊆ c.2)

def mono (c : Cell) : Bool := decide (c.1 ⊆ c.2 ∧ gate c.1 = gate c.2)

def Partition (L : List Cell) : Prop :=
  L.all mono = true ∧ ∀ x : Word, (L.filter (fun c => contains c x)).length = 1

theorem partition : Partition cells := by
  unfold Partition
  decide +kernel

theorem tight : ∀ c ∈ cells, (gate c.1 = false → c.2.card = 3) ∧
    (gate c.1 = true → c.1.card = 3) := by decide +kernel

theorem endpoints {A B Z : Word} (agree : gate A = gate B)
    (lo : A ⊆ Z) (hi : Z ⊆ B) : gate Z = gate A := by
  exact le_antisymm (le_trans (increasing hi) (le_of_eq agree.symm)) (increasing lo)

inductive Tree where
  | leaf
  | ask (i : Bit) (low high : Tree)

def Tree.valid : Tree → Word → Word → Bool
  | .leaf, A, B => gate A == gate B
  | .ask i t u, A, B => decide (i ∈ B ∧ i ∉ A) &&
      t.valid A (B.erase i) && u.valid (insert i A) B

def Tree.parts : Tree → Word → Word → List Cell
  | .leaf, A, B => [(A,B)]
  | .ask i t u, A, B => t.parts A (B.erase i) ++ u.parts (insert i A) B

open Tree

def andTwo (i j : Bit) := ask i leaf (ask j leaf leaf)
def orTwo (i j : Bit) := ask i (ask j leaf leaf) leaf

def witness : Tree := ask 0
  (ask 1 (ask 4 leaf (ask 5 leaf (orTwo 2 3)))
    (ask 2 (andTwo 3 5) (orTwo 3 4)))
  (ask 1 (ask 2 (andTwo 3 4) (orTwo 3 5))
    (ask 4 (ask 5 (andTwo 2 3) leaf) leaf))

theorem valid_tree : witness.valid ∅ univ = true := by decide +kernel

/-- A fresh query charges one new pin on either child. -/
theorem branches {A B : Word} {i : Bit} {t u : Tree}
    (h : (Tree.ask i t u).valid A B = true) :
    i ∈ B ∧ i ∉ A ∧ t.valid A (B.erase i) = true ∧ u.valid (insert i A) B = true := by
  simpa only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

def shape (c : Cell) : ℕ × ℕ := (c.1.card,6-c.2.card)

theorem cell_shape : cells.map shape =
    [(0,3),(1,3),(1,3),(2,3),(2,3),(1,3),(2,3),(2,3),(2,3),(2,3),
     (3,0),(3,1),(3,1),(3,2),(3,2),(3,1),(3,2),(3,2),(3,2),(3,2)] := by
  decide +kernel

theorem tree_shape : (witness.parts ∅ univ).map shape =
    [(0,3),(1,3),(2,4),(3,3),(3,2),
     (1,3),(2,3),(3,2),(2,3),(3,2),(3,1),
     (1,3),(2,3),(3,2),(2,3),(3,2),(3,1),
     (2,3),(3,3),(4,2),(3,1),(3,0)] := by decide +kernel

end Direct.Six
