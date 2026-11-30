import Std

/-!
# Endpoint routing after removing three singleton runs

The six ports represent distinct freed endpoint slots. Their natural-number
labels identify the residual path components. A singleton component can supply
two slots at the same vertex. Joining two components at opposite ends of a new
cell identifies their labels and uses the two chosen slots.
-/

namespace FlipCover

inductive Side where
  | u | v
  deriving DecidableEq

abbrev Port := Side × Fin 3

/-- No three distinct freed slots belong to one residual path component. -/
def CapacityTwo (component : Port → Nat) : Prop :=
  ∀ p q r, p ≠ q → p ≠ r → q ≠ r →
    component p = component q → component p ≠ component r

/-- Relabel the component of the second endpoint after a join. -/
def merge (a b x : Nat) : Nat := if x = b then a else x

private theorem twoLabels (f : Fin 3 → Nat)
    (h : f 0 = f 1 → f 0 ≠ f 2) :
    ∃ i j, f i ≠ f j := by
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 2, h h01⟩
  · exact ⟨0, 1, h01⟩

private theorem mergeThree (a b x y z : Nat)
    (single : x = y → x ≠ z)
    (atA : (x = a → y ≠ a) ∧ (x = a → z ≠ a) ∧ (y = a → z ≠ a))
    (atB : (x = b → y ≠ b) ∧ (x = b → z ≠ b) ∧ (y = b → z ≠ b)) :
    merge a b x = merge a b y → merge a b x ≠ merge a b z := by
  unfold merge
  split <;> split <;> split <;> omega

/-- Choose two U ports on distinct paths. After joining these paths through U,
two V ports still lie on distinct paths, allowing a second join through V. -/
theorem successiveJoins (c : Port → Nat) (cap : CapacityTwo c) :
    ∃ i j k l : Fin 3, c (.u, i) ≠ c (.u, j) ∧
      merge (c (.u, i)) (c (.u, j)) (c (.v, k)) ≠
      merge (c (.u, i)) (c (.u, j)) (c (.v, l)) := by
  have sideTriple (s : Side) :
      c (s, 0) = c (s, 1) → c (s, 0) ≠ c (s, 2) :=
    cap _ _ _ (by simp) (by simp) (by simp)
  obtain ⟨i, j, hij⟩ := twoLabels (fun t => c (.u, t)) (sideTriple .u)
  have exclusive (t k l : Fin 3) (hkl : k ≠ l) :
      c (.v, k) = c (.u, t) → c (.v, l) ≠ c (.u, t) := by
    intro hk hl
    exact cap (.u, t) (.v, k) (.v, l) (by simp) (by simp)
      (by simpa using hkl) hk.symm hl.symm
  have pairs (t : Fin 3) :=
    And.intro (exclusive t 0 1 (by decide))
      (And.intro (exclusive t 0 2 (by decide)) (exclusive t 1 2 (by decide)))
  obtain ⟨k, l, hkl⟩ := twoLabels
    (fun t => merge (c (.u, i)) (c (.u, j)) (c (.v, t)))
    (mergeThree _ _ _ _ _ (sideTriple .v) (pairs i) (pairs j))
  exact ⟨i, j, k, l, hij, hkl⟩

#print axioms successiveJoins

end FlipCover
