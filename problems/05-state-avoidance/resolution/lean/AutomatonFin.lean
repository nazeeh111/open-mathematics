import Automaton

namespace StateAvoidance.Counterexample

/-- The target has index zero, followed by the outer and guard registers. -/
def encodeState : State → Fin 20481
  | .q => 0
  | .outer i => ⟨i.val + 1, by
      have lt : i.val < 10240 := i.isLt
      omega⟩
  | .guard i => ⟨i.val + 10241, by
      have lt : i.val < 10240 := i.isLt
      omega⟩

def decodeState (i : Fin 20481) : State :=
  if zero : i.val = 0 then .q
  else if outer : i.val ≤ 10240 then .outer ⟨i.val - 1, by
    change i.val - 1 < 10240
    omega⟩
  else .guard ⟨i.val - 10241, by
    change i.val - 10241 < 10240
    have lt := i.isLt
    omega⟩

theorem decodeEncodeState (s : State) : decodeState (encodeState s) = s := by
  cases s with
  | q => rfl
  | outer i =>
    have lt : i.val < 10240 := i.isLt
    have small : i.val + 1 ≤ 10240 := by omega
    simp only [encodeState, decodeState, Nat.add_one_ne_zero, dite_false, small, dite_true,
      Nat.add_sub_cancel]
  | guard i =>
    have notSmall : ¬ i.val + 10241 ≤ 10240 := by omega
    have nonzero : i.val + 10241 ≠ 0 := by omega
    simp only [encodeState, decodeState, nonzero, notSmall, dite_false, Nat.add_sub_cancel]

theorem encodeDecodeState (i : Fin 20481) : encodeState (decodeState i) = i := by
  unfold decodeState
  split
  · apply Fin.ext
    change 0 = i.val
    symm
    assumption
  · split
    · apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    · apply Fin.ext
      change i.val - 10241 + 10241 = i.val
      omega

def encodeLetter : Letter → Fin 2
  | .a => 0
  | .b => 1

def decodeLetter (l : Fin 2) : Letter :=
  if l = 0 then .a else .b

theorem decodeEncodeLetter (l : Letter) : decodeLetter (encodeLetter l) = l := by
  cases l <;> decide

private theorem encodedWordDecodes (w : List Letter) :
    (w.map encodeLetter).map decodeLetter = w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [List.map_cons, decodeEncodeLetter, ih]

/-- The same total transition table on the domains used in the conjecture. -/
def stepFin (s : Fin 20481) (l : Fin 2) : Fin 20481 :=
  encodeState (step (decodeState s) (decodeLetter l))

theorem decodeRun (s : Fin 20481) (w : List (Fin 2)) :
    decodeState (run stepFin s w) = run step (decodeState s) (w.map decodeLetter) := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih =>
    change decodeState (run stepFin (stepFin s l) w) =
      run step (step (decodeState s) (decodeLetter l)) (w.map decodeLetter)
    rw [ih, stepFin, decodeEncodeState]

theorem stronglyConnectedFin : StronglyConnected stepFin := by
  intro s t
  obtain ⟨w, hw⟩ := stronglyConnected (decodeState s) (decodeState t)
  refine ⟨w.map encodeLetter, ?_⟩
  have h := decodeRun s (w.map encodeLetter)
  rw [encodedWordDecodes, hw] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState] using encoded

theorem synchronizingFin : Synchronizing stepFin := by
  refine ⟨resetWord.map encodeLetter, 0, ?_⟩
  intro s
  have h := decodeRun s (resetWord.map encodeLetter)
  rw [encodedWordDecodes, resetToQ] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState] using encoded

theorem noShortAvoiderFin
    (lower : ∀ w : List Letter, w.length ≤ 40960 → ¬ Avoids step .q w)
    (w : List (Fin 2)) (short : w.length ≤ 40960) :
    ¬ Avoids stepFin 0 w := by
  intro avoid
  apply lower (w.map decodeLetter) (by simpa using short)
  intro s hits
  apply avoid (encodeState s)
  have h := decodeRun (encodeState s) w
  rw [decodeEncodeState, hits] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState] using encoded

theorem refutesConjecture
    (lower : ∀ w : List Letter, w.length ≤ 40960 → ¬ Avoids step .q w) :
    ¬ StateAvoidance.Conjecture := by
  intro conjecture
  obtain ⟨w, short, avoids⟩ := conjecture 20481 2 (by decide) stepFin
    stronglyConnectedFin synchronizingFin 0
  exact noShortAvoiderFin lower w short avoids

end StateAvoidance.Counterexample
