import Automaton

namespace StateAvoidance.Counterexample

/-- A schedule of clock counts before gates, followed by a clock-only suffix. -/
def scheduleWord (windows : List Nat) (tail : Nat) : List Letter :=
  windows.flatMap blockWord ++ clockWord tail

theorem wordSchedule (word : List Letter) :
    ∃ windows tail, word = scheduleWord windows tail := by
  induction word with
  | nil => exact ⟨[], 0, rfl⟩
  | cons l w ih =>
    obtain ⟨windows, tail, hw⟩ := ih
    cases l with
    | a =>
      refine ⟨0 :: windows, tail, ?_⟩
      simpa only [scheduleWord, List.flatMap_cons, blockWord, List.append_assoc,
        clockWord, List.replicate_zero, List.nil_append, List.cons_append] using
        congrArg (List.cons Letter.a) hw
    | b =>
      cases windows with
      | nil =>
        refine ⟨[], tail + 1, ?_⟩
        simpa only [scheduleWord, List.flatMap_nil, List.nil_append, clockWord,
          List.replicate_succ] using congrArg (List.cons Letter.b) hw
      | cons k windows =>
        refine ⟨(k + 1) :: windows, tail, ?_⟩
        simpa only [scheduleWord, List.flatMap_cons, blockWord, List.append_assoc,
          clockWord, List.replicate_succ, List.cons_append] using
          congrArg (List.cons Letter.b) hw

theorem clockMod (s : State) (k : Nat) : clockBy (k % registerSize) s = clockBy k s := by
  cases s with
  | q => rfl
  | outer i =>
    apply congrArg State.outer
    apply Fin.ext
    exact Nat.add_mod_mod _ _ _
  | guard i =>
    apply congrArg State.guard
    apply Fin.ext
    exact Nat.add_mod_mod _ _ _

theorem blockMod (s : State) (k : Nat) : block (k % registerSize) s = block k s := by
  simp only [block, clockMod]

theorem clockByPreservesQ (s : State) (k : Nat) :
    clockBy k s = .q ↔ s = .q := by
  cases s <;> simp [clockBy, outerAt, guardAt]

theorem trailingClockPreservesQ (s : State) (k : Nat) :
    run step s (clockWord k) = .q ↔ s = .q := by
  rw [runClock]
  exact clockByPreservesQ s k

private theorem clockSurjective (k : Nat) (t : State) : ∃ s, clockBy k s = t := by
  refine ⟨clockBy (registerSize - k % registerSize) t, ?_⟩
  rw [← clockMod _ k, clockAdd]
  have h : registerSize - k % registerSize + k % registerSize = registerSize := by
    have lt : k % registerSize < registerSize := Nat.mod_lt _ (by decide)
    omega
  rw [h, ← clockMod t registerSize, Nat.mod_self, clockZero]

private theorem gateOntoImage {t : State} (ht : gateImage t) : ∃ s, gate s = t := by
  rcases ht with rfl | rfl | ⟨j, rfl⟩
  · exact ⟨guardAt 0, by decide⟩
  · exact ⟨.q, rfl⟩
  · refine ⟨outerAt j.val, ?_⟩
    have bound : j.val < 512 := j.isLt
    have boundReg : j.val < registerSize := by
      change j.val < 10240
      omega
    have notSpecial : ¬ (gatePhase ≤ j.val ∧ j.val < gatePhase + tapeWidth) := by
      change ¬ (9216 ≤ j.val ∧ j.val < 9216 + 512)
      omega
    have ph : (phase j.val).val = j.val := Nat.mod_eq_of_lt boundReg
    change gate (State.outer (phase j.val)) = outerAt j.val
    simp only [gate, ph, notSpecial, if_false, Nat.mod_eq_of_lt j.isLt]

theorem firstGateImage (k : Nat) (t : State) :
    (∃ s, run step s (blockWord k) = t) ↔ gateImage t := by
  constructor
  · rintro ⟨s, hs⟩
    rw [runBlock] at hs
    rw [← hs]
    exact gateImageOf _
  · intro ht
    obtain ⟨s, hs⟩ := gateOntoImage ht
    obtain ⟨u, hu⟩ := clockSurjective k s
    exact ⟨u, by rw [runBlock, block, hu, hs]⟩

def expensive (k : Nat) : Bool :=
  decide (8705 ≤ k % registerSize ∧ k % registerSize ≤ 9727)

theorem lengthSchedule (windows : List Nat) (tail : Nat) :
    (scheduleWord windows tail).length = (windows.map (· + 1)).sum + tail := by
  simp only [scheduleWord, List.length_append, clockWord, List.length_replicate]
  congr 1
  induction windows with
  | nil => rfl
  | cons k ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih,
      blockWord, clockWord, List.length_replicate, List.length_cons, List.length_nil]

private theorem windowsCost (windows : List Nat) :
    8706 * windows.countP expensive ≤ (windows.map (· + 1)).sum := by
  induction windows with
  | nil => decide
  | cons k ws ih =>
    by_cases he : expensive k = true
    · have phaseLower : 8705 ≤ k % registerSize := (of_decide_eq_true he).1
      have rawLower : k % registerSize ≤ k := Nat.mod_le _ _
      simp [List.countP_cons, he]
      omega
    · simp [List.countP_cons, he]
      omega

theorem expenseBound (windows : List Nat) (short : (windows.map (· + 1)).sum ≤ 40960) :
    windows.countP expensive ≤ 4 := by
  have cost := windowsCost windows
  omega

theorem atMostFourExpensive (windows : List Nat) (tail : Nat)
    (short : (scheduleWord windows tail).length ≤ 40960) :
    windows.countP expensive ≤ 4 := by
  rw [lengthSchedule] at short
  exact expenseBound windows (by omega)

theorem atMostFourOfShorter (initial : Nat) (windows : List Nat) (tail : Nat)
    (short : (blockWord initial ++ scheduleWord windows tail).length < 43531) :
    windows.countP expensive ≤ 4 := by
  have cost := windowsCost windows
  simp only [List.length_append, lengthSchedule, blockWord, clockWord,
    List.length_replicate, List.length_cons, List.length_nil] at short
  omega

end StateAvoidance.Counterexample
