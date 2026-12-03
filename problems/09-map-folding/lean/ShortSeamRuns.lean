import Std

namespace MapFolding.ShortSeamRuns

def Inside (l r a : Nat) : Prop := l < a ∧ a < r

def Cross (l r a b : Nat) : Prop :=
  (l < min a b ∧ min a b < r ∧ r < max a b) ∨
  (min a b < l ∧ l < max a b ∧ max a b < r)

/-- The mate on the page bounding an internal middle gap stays in the gap. -/
theorem mate_inside {l r a b : Nat} (inside : Inside l r a)
    (distinct : b ≠ l ∧ b ≠ r) (legal : ¬ Cross l r a b) : Inside l r b := by
  unfold Inside at *
  unfold Cross at legal
  omega

/-- A second minus in a two-cell run has an anchored predecessor and a
successor on the plus side. In an internal gap the port rule localizes it. -/
theorem second_minus {i g prev next : Nat} (minus : g ≤ i)
    (anchored : prev + 1 = i) (plus : i+1 < next)
    (mate : g = prev ∨ g = next) : g+1 = i := by omega

theorem first_plus {i g prev next : Nat} (plus : i < g)
    (minus : prev < i) (anchored : next = i+2)
    (mate : g = prev ∨ g = next) : g = i+2 := by omega

/-- Two hinges going from a common exterior region to the interior must
reverse their respective endpoint orders. -/
theorem reverse_mates {a b u v : Nat}
    (ends : a < u ∧ a < v ∧ b < u ∧ b < v)
    (distinct : a ≠ b ∧ u ≠ v)
    (legal : ¬ ((a < b ∧ b < u ∧ u < v) ∨ (b < a ∧ a < v ∧ v < u))) :
    a < b ↔ v < u := by omega

/-- Local mates of well-separated columns occupy strictly ordered gaps. -/
theorem separated_gaps {i j u v g h : Nat}
    (far : i+6 < j) (mu : u ≤ i+1) (mv : j ≤ v+1)
    (localU : g ≤ u+2) (localV : v ≤ h+1) : g < h := by omega

/-- Offset keys cannot change a sufficiently distant comparison. -/
theorem old_key_lt {c d x y r : Nat} (far : c+r < d) (offset : x ≤ r) :
    c+x < d+y := by omega

end MapFolding.ShortSeamRuns
