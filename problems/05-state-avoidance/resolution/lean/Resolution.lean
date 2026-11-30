import Shelter
import AutomatonFin

namespace StateAvoidance.Counterexample

private def present (w : List Letter) (t : State) : Prop :=
  ∃ s : State, run step s w = t

private theorem extendPresent (u v : List Letter) (s : State) (h : present u s) :
    present (u ++ v) (run step s v) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [runAppend, hx]⟩

private theorem guards (initial : Nat) (windows : List Nat)
    (short : windows.countP expensive ≤ 4) :
    present (blockWord initial ++ windows.flatMap blockWord) .q ∧
      present (blockWord initial ++ windows.flatMap blockWord) (guardAt 0) := by
  have inductiveProof (rev : List Nat) (bound : rev.reverse.countP expensive ≤ 4) :
      present (blockWord initial ++ rev.reverse.flatMap blockWord) .q ∧
        present (blockWord initial ++ rev.reverse.flatMap blockWord) (guardAt 0) := by
    induction rev with
    | nil =>
      simp only [List.reverse_nil, List.flatMap_nil, List.append_nil]
      exact ⟨(firstGateImage initial .q).mpr (Or.inl rfl),
        (firstGateImage initial (guardAt 0)).mpr (Or.inr (Or.inl rfl))⟩
    | cons k rev ih =>
      simp only [List.reverse_cons, List.countP_append, List.countP_singleton] at bound
      obtain ⟨oldQ, oldGuard⟩ := ih (by omega)
      let prefixWord := blockWord initial ++ rev.reverse.flatMap blockWord
      have newGuard : present (prefixWord ++ blockWord k) (guardAt 0) := by
        have h := extendPresent prefixWord (blockWord k) .q oldQ
        simpa only [runBlock, block, clockBy, gate] using h
      have newQ : present (prefixWord ++ blockWord k) .q := by
        by_cases active : k % 10240 = 9216
        · have costly : expensive k = true := by simp [expensive, registerSize, active]
          rw [if_pos costly] at bound
          obtain ⟨j, shelter⟩ := activeShelter rev.reverse (by omega) k active
          obtain ⟨s, start⟩ := (firstGateImage initial (outerAt j.val)).mpr
            (Or.inr (Or.inr ⟨j, rfl⟩))
          refine ⟨s, ?_⟩
          simpa only [prefixWord, List.append_assoc, runAppend, start] using
            (show run step s (blockWord initial ++ (rev.reverse.flatMap blockWord ++ blockWord k)) = .q by
              rw [runAppend, start, shelter])
        · have h := extendPresent prefixWord (blockWord k) (guardAt 0) oldGuard
          have transports : block k (guardAt 0) = .q := by
            change (if (0 % 10240 + k) % 10240 = 9216 then outerAt 0 else State.q) = _
            simp [active]
          rw [runBlock, transports] at h
          exact h
      simpa only [prefixWord, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc] using And.intro newQ newGuard
  simpa only [List.reverse_reverse] using
    inductiveProof windows.reverse (by simpa only [List.reverse_reverse] using short)

/-- Every word shorter than the stated lower bound has a starting state ending at q. -/
theorem targetPresent (w : List Letter) (short : w.length < 43531) :
    ∃ s, run step s w = .q := by
  obtain ⟨windows, tail, rfl⟩ := wordSchedule w
  cases windows with
  | nil =>
    exact ⟨.q, by simp only [scheduleWord, List.flatMap_nil, List.nil_append, runClock, clockBy]⟩
  | cons k xs =>
    have small : xs.countP expensive ≤ 4 := by
      apply atMostFourOfShorter k xs tail
      simpa only [scheduleWord, List.flatMap_cons, List.append_assoc] using short
    obtain ⟨s, hs⟩ := (guards k xs small).1
    refine ⟨s, ?_⟩
    have keeps := (trailingClockPreservesQ (run step s (blockWord k ++ xs.flatMap blockWord)) tail).mpr hs
    simpa only [scheduleWord, List.flatMap_cons, runAppend] using keeps

theorem avoidanceLowerBound (w : List Letter) (h : Avoids step .q w) : 43531 ≤ w.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨s, hs⟩ := targetPresent w short
  exact h s hs

theorem conjectureFalse : ¬ StateAvoidance.Conjecture := by
  apply refutesConjecture
  intro w short h
  have lower := avoidanceLowerBound w h
  omega

end StateAvoidance.Counterexample
