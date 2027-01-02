import Direct.SectionSpliceRequests

/-!
# Replaying a complete single-anchor scan

The learner first asks for the positive edge test. A positive answer
opens a second phase consisting of the masks, the tests for proper
factors and the readings for the accepted support proposals. Matching
the answers preserves both the requested words and the final list.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] [LinearOrder J]
    {f g : Event I} {W : J → Input (I ⊕ I)} {order : List I} {i : I} {b : ℕ}

def questions (W : J → Input (I ⊕ I)) (order : List I) (f : Event I) (i : I) (b : ℕ) :
    Finset (Input I) :=
  seed W i ∪
    match positive W (edge f i) with
    | none => ∅
    | some w =>
      track W i ∪ masks W order f i ∪
        (supports W order (edge f i) (b-1)).biUnion (readings W i w)

theorem replay (h : Replies f g (questions W order f i b)) :
    questions W order f i b = questions W order g i b ∧
    candidates W order f i b = candidates W order g i b := by
  have start := h.left.positive
  cases found : positive W (edge f i) with
  | none => simp only [questions, candidates, ← start, found, and_self]
  | some w =>
    have tail := h.right
    rw [found] at tail
    have eq := supports_replay tail.left.left tail.left.right (b-1)
    have trace := masks_replay tail.left.right
    constructor
    · simp only [questions, ← start, found, trace, eq]
    have images : (supports W order (edge f i) (b-1)).image (names W f i w) =
        (supports W order (edge f i) (b-1)).image (names W g i w) := by
      apply image_congr
      intro U hu
      exact names_replay (tail.right.part hu)
    simp only [candidates, ← start, found, ← eq, images]

theorem candidates_replay (agree : ∀ x ∈ questions W order f i b, f x = g x) :
    candidates W order f i b = candidates W order g i b :=
  (replay agree).2

theorem questions_replay (agree : ∀ x ∈ questions W order f i b, f x = g x) :
    questions W order f i b = questions W order g i b :=
  (replay agree).1

end Direct.Section.Splice
