import Direct.RepeatOptimizeGuard

/-!
# An executable learner with the prescribed face cap

The bounded scan stops with a constant if another distinct face would
exceed the cap. Otherwise it returns the minimizing entry of the root
table. Accuracy of the statistics prevents overflow and gives the uniform
error guarantee for the computed tree.
-/

open Finset UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

def dictionaryCap (I : Type) [Fintype I] (D m L : ℕ) : ℕ :=
  1 + 2 * (Fintype.card I)^2 *
    2^(27*D + Ledger.outside D m + 1 + 2 * Ledger.outside D m * L)

variable {I J : Type} [Fintype I] [Fintype J] {s r D m L : ℕ} {ε : ℚ} {t : DT I}

section
variable [DecidableEq I] (P : Problem I J)

/-- On overflow, return the better of the two estimated constants. -/
def boundedResult (s cap : ℕ) : Entry I :=
  match guardedTable P s P.D [blank] cap with
  | none => stop P blank
  | some T => readEntry T blank s

theorem boundedResult_eq (s cap : ℕ) :
    boundedResult P s cap =
      if (Ledger.dictionary (Allowed P)).card ≤ cap then result P s else stop P blank := by
  rw [boundedResult, guarded_root]
  by_cases room : (Ledger.dictionary (Allowed P)).card ≤ cap
  · simp only [if_pos room, result]
  simp only [if_neg room]

/-- Feasibility always holds. With room for the dictionary we attain the
minimum. Otherwise the output has exactly one leaf. -/
theorem boundedResult_spec (cap : ℕ) (pos : 1 ≤ s) :
    let o := (boundedResult P s cap).tree
    let count := (Ledger.dictionary (Allowed P)).card
    Unate.Candidate (Unate.empirical P.words P.labels) s P.D P.m P.rate o ∧
    (count ≤ cap → ∀ v, Unate.Candidate (Unate.empirical P.words P.labels) s P.D P.m P.rate v →
      Unate.score P.words P.labels blank o ≤ Unate.score P.words P.labels blank v) ∧
    (cap < count → ∃ b, o = .leaf b) := by
  rw [boundedResult_eq]
  by_cases room : (Ledger.dictionary (Allowed P)).card ≤ cap
  · rw [if_pos room]
    obtain ⟨valid, best⟩ := result_spec P pos
    exact ⟨valid, fun _ => best, fun large => (not_lt_of_ge room large).elim⟩
  rw [if_neg room]
  have ok := (valid_stop (d := P.D) P blank pos).feasible
  refine ⟨⟨ok.fresh, ok.short, ok.size, ok.supported⟩, fun h => (room h).elim, fun _ => ?_⟩
  obtain ⟨b, chosen⟩ := (stop_spec P blank).1
  exact ⟨b, congrArg Entry.tree chosen⟩

end

variable [LinearOrder I]

/-- The only inputs are examples and numerical parameters. The scan
of the coordinates uses their order. -/
def boundedLearn (Q : J → Input I) (label : J → Bool) (s D m L : ℕ) (ε : ℚ) : DT I :=
  (boundedResult (problem Q label D m (Unate.tau D ε)) s (dictionaryCap I D m L)).tree

theorem bounded_agrees (Q : J → Input I) (label : J → Bool) (s D m L : ℕ) (ε : ℚ)
    (room : (Ledger.dictionary
      (Unate.Available (Unate.empirical Q label) D m (Unate.tau D ε))).card ≤
        dictionaryCap I D m L) :
    boundedLearn Q label s D m L ε = learn Q label s D m ε := by
  let P := problem Q label D m (Unate.tau D ε)
  have enough : (Ledger.dictionary (Allowed P)).card ≤ dictionaryCap I D m L := room
  change (boundedResult P s (dictionaryCap I D m L)).tree = (result P s).tree
  rw [boundedResult_eq, if_pos enough]

/-- The bounded learner succeeds whenever both kinds of empirical means
are simultaneously accurate. -/
theorem bounded_accuracy {Q : J → Input I} {label : J → Bool}
    (u : Unate.IsUnate t.run) (fr : Fresh t blank) (size : t.leaves ≤ s)
    (read : ∀ i, occurs i t ≤ r) (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (length : 128 * (D:ℚ)^2 ≤ ε * 2^L)
    (moments : Unate.GoodMoments t.run Q label D (Unate.eta D))
    (labels : Unate.GoodLabels t.run Q label D (Unate.eta D)) :
    let U := Ledger.dictionary (Unate.Available (Unate.empirical Q label) D m (Unate.tau D ε))
    let o := boundedLearn Q label s D m L ε
    U.card ≤ 1 + 2 * (Fintype.card I)^2 *
      2^(27*D + Ledger.outside D m + 1 + 2 * Ledger.outside D m * L) ∧
    Unate.Within U blank o ∧ Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧
      ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) < ε := by
  have h := learn_accuracy u fr size read pos eps unit scale popular length moments labels
  simpa only [bounded_agrees Q label s D m L ε h.1] using h

end Direct.Repetition.Optimize
