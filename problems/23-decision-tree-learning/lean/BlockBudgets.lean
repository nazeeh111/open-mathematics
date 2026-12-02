import Lean

namespace DecisionTreeLearning.BlockBudgets

/-- Starting with at most `initial` active cells and retaining at most a factor
`growth` more cells each round bounds the active frontier at every stage. -/
theorem active_le (active : Nat → Nat) (initial growth : Nat)
    (initialBound : active 0 ≤ initial)
    (stepBound : ∀ stage, active (stage + 1) ≤ growth * active stage)
    (stage : Nat) : active stage ≤ growth ^ stage * initial := by
  induction stage with
  | zero => simpa using initialBound
  | succ stage ih =>
    calc
      active (stage + 1) ≤ growth * active stage := stepBound stage
      _ ≤ growth * (growth ^ stage * initial) := Nat.mul_le_mul_left growth ih
      _ = growth ^ (stage + 1) * initial := by
        rw [Nat.pow_succ, Nat.mul_comm (growth ^ stage) growth, Nat.mul_assoc]

/-- At stage `stage`, each active width-`block` cell has mass
`1 / 2^(block * stage)`. If the growth divided by `2^block` is at most
`num / den`, the total active mass is at most
`initial * (num / den)^stage`. The statement clears both denominators. -/
theorem active_mass_le (active : Nat → Nat) (initial growth block num den : Nat)
    (initialBound : active 0 ≤ initial)
    (stepBound : ∀ stage, active (stage + 1) ≤ growth * active stage)
    (ratioBound : den * growth ≤ num * 2 ^ block)
    (stage : Nat) :
    den ^ stage * active stage ≤ num ^ stage * initial * 2 ^ (block * stage) := by
  calc
    den ^ stage * active stage ≤ den ^ stage * (growth ^ stage * initial) :=
      Nat.mul_le_mul_left _ (active_le active initial growth initialBound stepBound stage)
    _ = (den * growth) ^ stage * initial := by
      rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (num * 2 ^ block) ^ stage * initial :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratioBound _)
    _ = num ^ stage * initial * 2 ^ (block * stage) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The count accumulated strictly before a given stage. -/
def priorCount (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | stage + 1 => priorCount count stage + count stage

/-- If each active cell has at most `batchLeaves` newly terminal children,
the terminal leaves produced by the first `rounds` batches together with
the final active cells are bounded by a geometric sum. -/
theorem terminal_count_le (active terminal : Nat → Nat) (initial growth batchLeaves : Nat)
    (initialBound : active 0 ≤ initial)
    (stepBound : ∀ stage, active (stage + 1) ≤ growth * active stage)
    (terminalBound : ∀ stage, terminal stage ≤ batchLeaves * active stage)
    (rounds : Nat) :
    priorCount terminal rounds + active rounds ≤
      batchLeaves * initial * priorCount (fun stage => growth ^ stage) rounds +
        growth ^ rounds * initial := by
  have activeBound := active_le active initial growth initialBound stepBound
  have priorBound : ∀ rounds, priorCount terminal rounds ≤
      batchLeaves * initial * priorCount (fun stage => growth ^ stage) rounds := by
    intro rounds
    induction rounds with
    | zero => simp [priorCount]
    | succ rounds ih =>
      have step : terminal rounds ≤ batchLeaves * initial * growth ^ rounds := by
        calc
          terminal rounds ≤ batchLeaves * active rounds := terminalBound rounds
          _ ≤ batchLeaves * (growth ^ rounds * initial) :=
            Nat.mul_le_mul_left _ (activeBound rounds)
          _ = batchLeaves * initial * growth ^ rounds := by
            rw [Nat.mul_comm (growth ^ rounds) initial, ← Nat.mul_assoc]
      simpa only [priorCount, Nat.mul_add] using Nat.add_le_add ih step
  exact Nat.add_le_add (priorBound rounds) (activeBound rounds)

example : priorCount (fun stage => 2 ^ stage) 4 = 15 := by decide

#print axioms active_le
#print axioms active_mass_le
#print axioms terminal_count_le

end DecisionTreeLearning.BlockBudgets
