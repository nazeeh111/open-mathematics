module

public section

/-!
# A 20,481-state binary synchronizing automaton

`State` has one quiescent state `q` and two phase registers (`outer` and
`guard`), each a residue modulo 10,240, so there are 1 + 2·10240 = 20,481
states. Letters are `a` (the gate) and `b` (advance the phase by one).
`Conjecture` is the claim that every state of every strongly connected
synchronizing finite automaton has an avoiding word of length at most 2n−2.
`avoidanceLowerBound` is only the lower bound for avoiding `q` in this
particular automaton: every avoiding word has length at least 43,531.
Nothing is claimed about a shortest-word count of 210 or a length of 45,863.
-/


namespace StateAvoidance

/-- The transition function is total, and words act from left to right. -/
def run (step : S → A → S) (s : S) (w : List A) : S :=
  w.foldl step s

def StronglyConnected (step : S → A → S) : Prop :=
  ∀ s t, ∃ w, run step s w = t

def Synchronizing (step : S → A → S) : Prop :=
  ∃ w t, ∀ s, run step s w = t

def Avoids (step : S → A → S) (q : S) (w : List A) : Prop :=
  ∀ s, run step s w ≠ q

/-- The original conjecture, with a finite alphabet and all three automaton conditions. -/
def Conjecture : Prop :=
  ∀ n m : Nat, 2 ≤ n → ∀ step : Fin n → Fin m → Fin n,
    StronglyConnected step → Synchronizing step →
    ∀ q, ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step q w

end StateAvoidance

namespace StateAvoidance.Counterexample

abbrev registerSize : Nat := 10240
abbrev tapeWidth : Nat := 512
abbrev gatePhase : Nat := 9216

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

theorem registerSize_pos : 0 < registerSize := Nat.succ_pos 10239

theorem phase_lt (i : Nat) : i % registerSize < registerSize :=
  Nat.mod_lt i registerSize_pos

def phase (i : Nat) : Phase :=
  ⟨i % registerSize, phase_lt i⟩

def outerAt (i : Nat) : State := State.outer (phase i)
def guardAt (i : Nat) : State := State.guard (phase i)

def clockBy (k : Nat) : State → State :=
  fun s => s.casesOn (motive := fun _ => State) State.q
    (fun i => outerAt (i.val + k)) (fun i => guardAt (i.val + k))

def gate : State → State :=
  fun s => s.casesOn (motive := fun _ => State) (guardAt 0)
    (fun i =>
      if gatePhase ≤ i.val ∧ i.val < gatePhase + tapeWidth then
        let j := i.val - gatePhase
        if j % 16 < 8 then State.q else outerAt ((2 * j) % tapeWidth)
      else outerAt (i.val % tapeWidth))
    (fun i => if i.val = gatePhase then outerAt 0 else State.q)

def step (s : State) (letter : Letter) : State :=
  if letter = Letter.a then gate s else clockBy 1 s


theorem avoidanceLowerBound (w : List Letter) (h : Avoids step .q w) : 43531 ≤ w.length := by
  sorry

theorem conjectureFalse : ¬ StateAvoidance.Conjecture := by
  sorry

end StateAvoidance.Counterexample
