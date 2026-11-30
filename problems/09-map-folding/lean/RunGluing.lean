import Std

/-!
Order facts for monotone compression of runs, and a general fooling-set
argument for summaries with a sound gluing rule. The two parts are independent.
-/

namespace MapFolding.RunGluing

/-- The endpoints are named lower then upper within each of the two hinges. -/
def Alternates (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

private theorem strict_iff_of_distinct (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) {x y : Nat} (distinct : run x ≠ run y) :
    run x < run y ↔ x < y := by
  constructor
  · intro h
    by_cases ordered : x < y
    · exact ordered
    · have wrong := monotone y x (by omega)
      omega
  · intro h
    have le := monotone x y (Nat.le_of_lt h)
    omega

/-- Compression preserves and reflects alternation when an endpoint of
one hinge never shares a run with an endpoint of the other hinge. -/
theorem alternates_iff_of_distinct_runs (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) (a b c d : Nat)
    (ac : run a ≠ run c) (ad : run a ≠ run d)
    (bc : run b ≠ run c) (bd : run b ≠ run d) :
    Alternates (run a) (run b) (run c) (run d) ↔ Alternates a b c d := by
  simp only [Alternates,
    strict_iff_of_distinct run monotone ac, strict_iff_of_distinct run monotone ac.symm,
    strict_iff_of_distinct run monotone ad, strict_iff_of_distinct run monotone bc.symm,
    strict_iff_of_distinct run monotone bd, strict_iff_of_distinct run monotone bd.symm]

/-- A same-run hinge can only be split by an endpoint on that same run. -/
theorem inside_same_run (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) {a b x : Nat}
    (same : run a = run b) (inside : a < x ∧ x < b) : run x = run a := by
  have first := monotone a x (Nat.le_of_lt inside.1)
  have last := monotone x b (Nat.le_of_lt inside.2)
  omega

theorem alternation_with_same_run (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) {a b c d : Nat}
    (same : run a = run b) (alternation : Alternates a b c d) :
    run c = run a ∨ run d = run a := by
  rcases alternation with ⟨ac, cb, _⟩ | ⟨_, ad, db⟩
  · exact Or.inl (inside_same_run run monotone same ⟨ac, cb⟩)
  · exact Or.inr (inside_same_run run monotone same ⟨ad, db⟩)

theorem no_alternation_with_avoided_run (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) {a b c d : Nat}
    (same : run a = run b) (cElsewhere : run c ≠ run a) (dElsewhere : run d ≠ run a) :
    ¬ Alternates a b c d := by
  intro alternation
  exact (alternation_with_same_run run monotone same alternation).elim cElsewhere dElsewhere

/-- A hinge internal to a run cannot cross a hinge from a different
contiguous block. Any endpoint of the second hinge on the first hinge's
run must lie on the same side of the first hinge's entire block. -/
theorem no_alternation_of_separated_blocks (run : Nat → Nat)
    (monotone : ∀ x y, x ≤ y → run x ≤ run y) {a b c d : Nat}
    (same : run a = run b)
    (separated :
      ((run c = run a → c < a) ∧ (run d = run a → d < a)) ∨
      ((run c = run a → b < c) ∧ (run d = run a → b < d))) :
    ¬ Alternates a b c d := by
  intro alternation
  rcases alternation with ⟨ac, cb, _⟩ | ⟨_, ad, db⟩
  · have inRun := inside_same_run run monotone same ⟨ac, cb⟩
    rcases separated with h | h
    · have wrong := h.1 inRun
      omega
    · have wrong := h.1 inRun
      omega
  · have inRun := inside_same_run run monotone same ⟨ad, db⟩
    rcases separated with h | h
    · have wrong := h.2 inRun
      omega
    · have wrong := h.2 inRun
      omega

/-- If diagonal witnesses have compatible summaries, sharing the left
summary with a different diagonal witness makes the crossed pair feasible.
Thus in a fooling set the left summary must distinguish all diagonal witnesses. -/
theorem left_summary_injective
    (left : Index → L) (right : Index → R)
    (compatible : L → R → Prop) (feasible : Index → Index → Prop)
    (diagonal : ∀ x, compatible (left x) (right x))
    (glue : ∀ x y, compatible (left x) (right y) → feasible x y)
    (onlyDiagonal : ∀ x y, feasible x y → x = y) :
    ∀ {x y}, left x = left y → x = y := by
  intro x y same
  apply onlyDiagonal x y
  apply glue x y
  rw [same]
  exact diagonal y

/-- The right summary of each diagonal witness must distinguish it as well. -/
theorem right_summary_injective
    (left : Index → L) (right : Index → R)
    (compatible : L → R → Prop) (feasible : Index → Index → Prop)
    (diagonal : ∀ x, compatible (left x) (right x))
    (glue : ∀ x y, compatible (left x) (right y) → feasible x y)
    (onlyDiagonal : ∀ x y, feasible x y → x = y) :
    ∀ {x y}, right x = right y → x = y := by
  intro x y same
  apply onlyDiagonal x y
  apply glue x y
  rw [← same]
  exact diagonal x

end MapFolding.RunGluing
