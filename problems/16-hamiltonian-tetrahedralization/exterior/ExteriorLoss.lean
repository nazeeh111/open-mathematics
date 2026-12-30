import Std

/-!
Elementary parts of the proof for linear loss outside the visible edge fan.
All statements use natural numbers, lists and the displayed local degrees.
Geometry and the translation of tetrahedra into cuts are proved in the text.
-/

namespace ExteriorLoss

/-- A traversal step counts once exactly when it crosses the threshold. -/
def jump (i x y : Nat) : Nat :=
  if x < i then (if y < i then 0 else 1) else (if y < i then 1 else 0)

def crossings (i x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => jump i x y + crossings i y ys

def finish (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => finish y ys

theorem cutParity (i x : Nat) (xs : List Nat) :
    crossings i x xs % 2 = jump i x (finish x xs) := by
  induction xs generalizing x with
  | nil =>
      simp only [crossings, finish, jump]
      split <;> simp_all
  | cons y ys ih =>
      specialize ih y
      rw [crossings, finish]
      unfold jump at *
      by_cases a : x < i <;> by_cases b : y < i <;>
        by_cases d : finish y ys < i <;>
        simp only [a, b, d, if_true, if_false] at * <;> omega

/-- Every step crosses both thresholds or neither. -/
def sameSteps (i j x : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => jump i x y = jump j x y ∧ sameSteps i j y ys

theorem noMiddle (i j x : Nat) (xs : List Nat)
    (start : x < i ∨ j ≤ x) (h : sameSteps i j x xs) :
    ∀ z ∈ x :: xs, z < i ∨ j ≤ z := by
  induction xs generalizing x with
  | nil =>
      simpa using start
  | cons y ys ih =>
      rw [sameSteps] at h
      have hy : y < i ∨ j ≤ y := by
        have hx := h.1
        unfold jump at hx
        by_cases a : x < i <;> by_cases b : x < j <;>
          by_cases c : y < i <;> by_cases d : y < j <;>
          simp only [a, b, c, d, if_true, if_false] at hx <;> omega
      intro z hz
      rcases List.mem_cons.mp hz with e | h'
      · simpa [e] using start
      · exact ih y hy h.2 z h'

/-- Three binary horizontal edge choices across a split cut. -/
structure Cut where
  upper : Nat
  middle : Nat
  lower : Nat
  up : upper ≤ 1
  mid : middle ≤ 1
  low : lower ≤ 1

def Cut.odd (u : Cut) : Prop := (u.upper + u.middle + u.lower) % 2 = 1

def Cut.onlyMiddle (u : Cut) : Prop :=
  u.upper = 0 ∧ u.middle = 1 ∧ u.lower = 0

/-- x,y choose the two direct vertical edges. b records the two-cell
connection from the upper to the lower row. -/
def degrees (u v : Cut) (x y b : Nat) : Prop :=
    x ≤ 1 ∧ y ≤ 1 ∧
    u.upper + v.upper + x + b = 2 ∧
    u.middle + v.middle + x + y = 2 ∧
    u.lower + v.lower + y + b = 2

theorem splitChoice (u v : Cut) (x y b : Nat)
    (hu : u.odd) (hv : v.odd) (hb : b ≤ 1) (deg : degrees u v x y b) :
    (u.onlyMiddle ∨ v.onlyMiddle) ↔ b = 1 := by
  have := u.up
  have := u.mid
  have := u.low
  have := v.up
  have := v.mid
  have := v.low
  unfold Cut.odd at hu hv
  unfold Cut.onlyMiddle
  unfold degrees at deg
  omega

theorem splitImpossible (l u v r : Cut) (x₁ y₁ x₂ y₂ x₃ y₃ : Nat)
    (hl : l.odd) (hu : u.odd) (hv : v.odd) (hr : r.odd)
    (a : degrees l u x₁ y₁ 0) (b : degrees u v x₂ y₂ 1)
    (c : degrees v r x₃ y₃ 0) : False := by
  have h₁ := splitChoice l u x₁ y₁ 0 hl hu (by decide) a
  have h₂ := splitChoice u v x₂ y₂ 1 hu hv (by decide) b
  have h₃ := splitChoice v r x₃ y₃ 0 hv hr (by decide) c
  rcases h₂.mpr rfl with w | w
  · exact Nat.zero_ne_one (h₁.mp (Or.inr w))
  · exact Nat.zero_ne_one (h₃.mp (Or.inl w))

/-- For an unsplit cut, top and bottom each contribute at most one edge.
One additional edge, outside the two rows, crosses the cut. -/
theorem unsplitChoice (l₁ l₂ r₁ r₂ x : Nat)
    (hl₁ : l₁ ≤ 1) (hl₂ : l₂ ≤ 1) (hr₁ : r₁ ≤ 1) (hr₂ : r₂ ≤ 1)
    (cl : (l₁ + l₂ + 1) % 2 = 1) (cr : (r₁ + r₂ + 1) % 2 = 1)
    (top : l₁ + r₁ + 1 + x = 2) :
    (l₁ = 0 ∧ l₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 0) := by
  omega

/-- Two intact unsplit blocks would give two cuts with identical
crossing steps and an intervening column of the traversal. -/
theorem secondZeroImpossible (i j x z : Nat) (xs : List Nat)
    (hx : x < i) (hz : z ∈ x :: xs) (lo : i ≤ z) (hi : z < j)
    (h : sameSteps i j x xs) : False := by
  have w := noMiddle i j x xs (.inl hx) h z hz
  omega

/-- A loss in a different block must be charged separately. -/
theorem blockCount (l r damaged exceptional ordinary : Nat)
    (partition : max l r + 3 ≤ damaged + exceptional + ordinary)
    (h₁ : exceptional ≤ 1) (h₂ : ordinary ≤ 1) :
    max l r + 1 ≤ damaged ∧ (exceptional = 0 → max l r + 2 ≤ damaged) := by
  omega

#print axioms cutParity
#print axioms noMiddle
#print axioms splitChoice
#print axioms splitImpossible
#print axioms unsplitChoice
#print axioms secondZeroImpossible
#print axioms blockCount

end ExteriorLoss
