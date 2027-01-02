import Direct.SectionSpliceTrace

/-!
# Replaying the adaptive sequence of masks

Agreeing on all answers in a transcript preserves the stopping points
of the prefix scans and therefore the entire transcript, including
repeated tests.
-/

namespace Direct.Section.Splice

variable {I : Type} [DecidableEq I] {q r : Query I} {C M : Finset I}
    {xs order : List I} {T : Table I} {P : I → Finset I}

theorem seekTrace_replay (h : Same q r (seekTrace q C M xs)) :
    seekTrace q C M xs = seekTrace r C M xs := by
  induction xs generalizing M with
  | nil => rfl
  | cons i xs ih =>
    rw [seekTrace] at h
    have eq : q C (insert i M) = r C (insert i M) := h _ List.mem_cons_self
    rw [seekTrace, seekTrace, ← eq]
    by_cases yes : q C (insert i M) = true
    · rw [if_pos yes, if_pos yes]
    rw [if_neg yes, if_neg yes]
    rw [if_neg yes] at h
    exact congrArg _ (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem scanTrace_replay (h : Same q r (scanTrace q order P xs)) :
    scanTrace q order P xs = scanTrace r order P xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [scanTrace] at h
    have tail := h.right
    rw [scanTrace, scanTrace, seekTrace_replay h.left, ← seek_replay h.left]
    cases ask : seek q (P i) ∅ order with
    | some _ => rfl
    | none =>
      rw [ask] at tail
      exact congrArg _ (ih tail)

theorem buildTrace_replay {k : ℕ} (h : Same q r (buildTrace q order k T)) :
    buildTrace q order k T = buildTrace r order k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [buildTrace] at h
    have tail := h.right
    rw [buildTrace, buildTrace, scanTrace_replay h.left, ← scan_replay h.left]
    cases ask : scan q order (lookup T) order with
    | none => rfl
    | some ij =>
      rw [ask] at tail
      exact congrArg _ (ih tail)

theorem transcript_replay [Fintype I] (h : Same q r (transcript q order)) :
    transcript q order = transcript r order :=
  buildTrace_replay h

end Direct.Section.Splice
