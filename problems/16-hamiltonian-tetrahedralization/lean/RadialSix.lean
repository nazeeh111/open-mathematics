import Std

/- Exact length and parity calculation for the excursions in a radial graph.
The embedding and the exchanges across quadrilateral faces are written proofs. -/
namespace RadialSix

inductive Site where
  | u | f | a | g | b | h
  deriving DecidableEq

def lower : Site → Nat
  | .u => 4
  | .f | .h => 3
  | .a | .b => 2
  | .g => 1

def evenSite : Site → Bool
  | .u | .a | .b => true
  | _ => false

def adjacent : Site → Site → Bool
  | .u, .f | .f, .u | .f, .a | .a, .f
  | .a, .g | .g, .a | .g, .b | .b, .g
  | .b, .h | .h, .b | .h, .u | .u, .h => true
  | _, _ => false

def possible (i j : Site) (k : Nat) : Prop :=
  (k = 2 ∧ ((i = .a ∧ j = .b) ∨ (i = .b ∧ j = .a) ∨
    ((i = .f ∨ i = .h) ∧ j = .g) ∨ (i = .g ∧ (j = .f ∨ j = .h)))) ∨
  (k = 3 ∧ (((i = .a ∨ i = .b) ∧ j = .g) ∨ (i = .g ∧ (j = .a ∨ j = .b))))

/-- The inequalities force both shortest return paths and the listed ends. -/
theorem excursions (i j : Site) (k r s : Nat)
    (distinct : i ≠ j) (len : 2 ≤ k)
    (parity : k % 2 = if evenSite i = evenSite j then 0 else 1)
    (left : lower i ≤ r) (right : lower j ≤ s) (total : r + k + s = 6) :
    r = lower i ∧ s = lower j ∧ possible i j k := by
  cases i <;> cases j <;>
    simp_all [lower, evenSite, possible] <;> omega

/-- An edge between opposite classes that skips both cyclic neighbors
    necessarily joins one of the three black vertices to its opposite face. -/
theorem chords (x y : Site) (b : evenSite x = true) (w : evenSite y = false)
    (d : adjacent x y = false) :
    (x = .u ∧ y = .g) ∨ (x = .a ∧ y = .h) ∨ (x = .b ∧ y = .f) := by
  cases x <;> cases y <;> simp_all [evenSite, adjacent]

#print axioms excursions
#print axioms chords
end RadialSix
