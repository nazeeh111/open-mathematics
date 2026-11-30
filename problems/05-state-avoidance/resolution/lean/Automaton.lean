import StateAvoidance

namespace StateAvoidance.Counterexample

def registerSize : Nat := 10240
def tapeWidth : Nat := 512
def gatePhase : Nat := 9216

abbrev Phase := Fin registerSize

inductive State where
  | q
  | outer (phase : Phase)
  | guard (phase : Phase)
  deriving DecidableEq

inductive Letter where
  | a
  | b
  deriving DecidableEq

def phase (i : Nat) : Phase :=
  ⟨i % registerSize, Nat.mod_lt _ (by decide)⟩

def outerAt (i : Nat) : State := State.outer (phase i)
def guardAt (i : Nat) : State := State.guard (phase i)

def clockBy (k : Nat) : State → State
  | .q => .q
  | .outer i => outerAt (i.val + k)
  | .guard i => guardAt (i.val + k)

def gate : State → State
  | .q => guardAt 0
  | .guard i => if i.val = gatePhase then outerAt 0 else .q
  | .outer i =>
    if gatePhase ≤ i.val ∧ i.val < gatePhase + tapeWidth then
      let j := i.val - gatePhase
      if j % 16 < 8 then .q else outerAt ((2 * j) % tapeWidth)
    else outerAt (i.val % tapeWidth)

def step (s : State) (letter : Letter) : State :=
  match letter with
  | .a => gate s
  | .b => clockBy 1 s

def clockWord (k : Nat) : List Letter := List.replicate k .b

def blockWord (k : Nat) : List Letter := clockWord k ++ [.a]

def block (k : Nat) (s : State) : State := gate (clockBy k s)

theorem runAppend (s : State) (u v : List Letter) :
    run step s (u ++ v) = run step (run step s u) v :=
  List.foldl_append

private theorem phaseVal (i : Phase) : phase i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem clockZero (s : State) : clockBy 0 s = s := by
  cases s <;> simp [clockBy, outerAt, guardAt, phaseVal]

private theorem phaseAdd (i j k : Nat) :
    phase ((phase (i + j)).val + k) = phase (i + (j + k)) := by
  apply Fin.ext
  change ((i + j) % registerSize + k) % registerSize = (i + (j + k)) % registerSize
  rw [Nat.mod_add_mod]
  rw [Nat.add_assoc]

theorem clockAdd (j k : Nat) (s : State) :
    clockBy k (clockBy j s) = clockBy (j + k) s := by
  cases s with
  | q => rfl
  | outer i =>
    change State.outer (phase ((phase (i.val + j)).val + k)) = State.outer (phase (i.val + (j + k)))
    rw [phaseAdd]
  | guard i =>
    change State.guard (phase ((phase (i.val + j)).val + k)) = State.guard (phase (i.val + (j + k)))
    rw [phaseAdd]

theorem runClock (s : State) (k : Nat) : run step s (clockWord k) = clockBy k s := by
  induction k generalizing s with
  | zero => exact (clockZero s).symm
  | succ k ih =>
    change run step (clockBy 1 s) (clockWord k) = clockBy (k + 1) s
    rw [ih, clockAdd, Nat.add_comm 1 k]

theorem runBlock (s : State) (k : Nat) : run step s (blockWord k) = block k s := by
  rw [blockWord, runAppend, runClock]
  rfl

private def distanceTo (i : Phase) (j : Phase) : Nat :=
  (registerSize - i.val) + j.val

private theorem reachPhase (i j : Phase) :
    phase (i.val + distanceTo i j) = j := by
  have h : i.val + distanceTo i j = registerSize + j.val := by
    unfold distanceTo
    have hi := i.isLt
    omega
  rw [h]
  apply Fin.ext
  change (registerSize + j.val) % registerSize = j.val
  rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem outerClockReach (i j : Phase) :
    run step (.outer i) (clockWord (distanceTo i j)) = .outer j := by
  rw [runClock]
  change State.outer (phase (i.val + distanceTo i j)) = State.outer j
  rw [reachPhase]

private theorem guardClockReach (i j : Phase) :
    run step (.guard i) (clockWord (distanceTo i j)) = .guard j := by
  rw [runClock]
  change State.guard (phase (i.val + distanceTo i j)) = State.guard j
  rw [reachPhase]

private theorem reachesQ : ∀ s : State, ∃ w, run step s w = .q := by
  intro s
  cases s with
  | q => exact ⟨[], rfl⟩
  | outer i =>
    refine ⟨clockWord (distanceTo i (phase gatePhase)) ++ [.a], ?_⟩
    rw [runAppend, outerClockReach]
    decide
  | guard i =>
    refine ⟨clockWord (distanceTo i (phase 0)) ++ [.a], ?_⟩
    rw [runAppend, guardClockReach]
    decide

private theorem qReaches : ∀ s : State, ∃ w, run step .q w = s := by
  intro s
  cases s with
  | q => exact ⟨[], rfl⟩
  | outer i =>
    refine ⟨([.a] ++ blockWord gatePhase) ++ clockWord (distanceTo (phase 0) i), ?_⟩
    rw [runAppend, runAppend, runBlock]
    change run step (block gatePhase (guardAt 0)) (clockWord (distanceTo (phase 0) i)) = .outer i
    change run step (.outer (phase 0)) (clockWord (distanceTo (phase 0) i)) = .outer i
    exact outerClockReach _ _
  | guard i =>
    refine ⟨[.a] ++ clockWord (distanceTo (phase 0) i), ?_⟩
    rw [runAppend]
    exact guardClockReach _ _

theorem stronglyConnected : StronglyConnected step := by
  intro s t
  obtain ⟨u, hu⟩ := reachesQ s
  obtain ⟨v, hv⟩ := qReaches t
  exact ⟨u ++ v, by rw [runAppend, hu, hv]⟩

def B : State → State := block gatePhase
def C : State → State := block (gatePhase + 1)

def core (s : State) : Prop := s = .q ∨ s = guardAt 0 ∨ s = outerAt 0

def gateImage (s : State) : Prop :=
  s = .q ∨ s = guardAt 0 ∨ ∃ j : Fin tapeWidth, s = outerAt j.val

theorem gateImageOf (s : State) : gateImage (gate s) := by
  have widthPositive : 0 < tapeWidth := by decide
  cases s with
  | q => exact Or.inr (Or.inl rfl)
  | guard i =>
    simp only [gate]
    split
    · exact Or.inr (Or.inr ⟨⟨0, widthPositive⟩, rfl⟩)
    · exact Or.inl rfl
  | outer i =>
    simp only [gate]
    split
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨⟨(2 * (i.val - gatePhase)) % tapeWidth,
          Nat.mod_lt _ widthPositive⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val % tapeWidth, Nat.mod_lt _ widthPositive⟩, rfl⟩)

private def drain (s : State) : State := B (B (B (B (B s))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem drainTape : ∀ j : Fin tapeWidth, core (drain (outerAt j.val)) := by
  unfold core
  change ∀ j : Fin 512, drain (outerAt j.val) = State.q ∨
    drain (outerAt j.val) = guardAt 0 ∨ drain (outerAt j.val) = outerAt 0
  decide

private theorem drainGate (s : State) : core (drain (gate s)) := by
  rcases gateImageOf s with h | h | ⟨j, h⟩
  · rw [h]
    change drain .q = .q ∨ drain .q = guardAt 0 ∨ drain .q = outerAt 0
    decide
  · rw [h]
    change drain (guardAt 0) = .q ∨ drain (guardAt 0) = guardAt 0 ∨ drain (guardAt 0) = outerAt 0
    decide
  · rw [h]
    exact drainTape j

private theorem finishCore {s : State} (hs : core s) : C (B (C s)) = .q := by
  rcases hs with rfl | rfl | rfl <;> decide

def resetWord : List Letter :=
  [.a] ++ blockWord gatePhase ++ blockWord gatePhase ++ blockWord gatePhase ++
  blockWord gatePhase ++ blockWord gatePhase ++ blockWord (gatePhase + 1) ++
  blockWord gatePhase ++ blockWord (gatePhase + 1)

theorem resetToQ (s : State) : run step s resetWord = .q := by
  unfold resetWord
  simp only [runAppend, runBlock]
  change C (B (C (drain (gate s)))) = .q
  exact finishCore (drainGate s)

theorem synchronizing : Synchronizing step := ⟨resetWord, .q, resetToQ⟩

end StateAvoidance.Counterexample
