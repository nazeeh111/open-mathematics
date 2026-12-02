import Lean

namespace DecisionTreeLearning.MacroBudget

structure Child where
  allocation : Nat
  budget : Nat

structure Expansion where
  budget : Nat
  continuing : List Child

def nextBudgets (parents : List Expansion) : List Nat :=
  parents.flatMap (fun p => p.continuing.map Child.budget)

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem childBudgetSum (growth : Nat) (children : List Child)
    (cap : ∀ child ∈ children, child.budget ≤ growth * child.allocation) :
    (children.map Child.budget).sum ≤ growth * (children.map Child.allocation).sum := by
  induction children with
  | nil => simp
  | cons child children ih =>
    have head := cap child (by simp)
    have tail := ih (fun other hm => cap other (by simp [hm]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add head tail

/-- A round increases the total budget by at most the growth factor.
Stopped children need no allocation in this accounting. -/
theorem roundBudget (growth : Nat) (parents : List Expansion)
    (allocations : ∀ p ∈ parents, (p.continuing.map Child.allocation).sum ≤ p.budget)
    (childCap : ∀ p ∈ parents, ∀ child ∈ p.continuing,
      child.budget ≤ growth * child.allocation) :
    (nextBudgets parents).sum ≤ growth * (parents.map Expansion.budget).sum := by
  induction parents with
  | nil => simp [nextBudgets]
  | cons p parents ih =>
    have children := childBudgetSum growth p.continuing (childCap p (by simp))
    have head := Nat.le_trans children (Nat.mul_le_mul_left growth (allocations p (by simp)))
    have tail := ih (fun other hm => allocations other (by simp [hm]))
      (fun other hm => childCap other (by simp [hm]))
    simp only [nextBudgets, List.flatMap_cons, sumAppend, List.map_cons, List.sum_cons,
      Nat.mul_add] at tail ⊢
    exact Nat.add_le_add head tail

/-- A schedule records the active budgets after a specified number of
rounds. Each next round starts from exactly the continuing children. -/
inductive Rounds (growth : Nat) : Nat → List Nat → List Nat → Prop where
  | zero (budgets : List Nat) : Rounds growth 0 budgets budgets
  | step (parents : List Expansion) (j : Nat) (final : List Nat)
      (allocations : ∀ p ∈ parents, (p.continuing.map Child.allocation).sum ≤ p.budget)
      (childCap : ∀ p ∈ parents, ∀ child ∈ p.continuing,
        child.budget ≤ growth * child.allocation)
      (rest : Rounds growth j (nextBudgets parents) final) :
      Rounds growth (j + 1) (parents.map Expansion.budget) final

/-- Total active budget after `j` rounds is at most growth to the power
`j` times the initial budget. -/
theorem iteratedBudget {growth rounds : Nat} {initial active : List Nat}
    (schedule : Rounds growth rounds initial active) :
    active.sum ≤ growth ^ rounds * initial.sum := by
  induction schedule with
  | zero budgets => simp
  | step parents j final allocations childCap rest ih =>
    have oneRound := roundBudget growth parents allocations childCap
    calc
      _ ≤ growth ^ j * (nextBudgets parents).sum := ih
      _ ≤ growth ^ j * (growth * (parents.map Expansion.budget).sum) :=
        Nat.mul_le_mul_left _ oneRound
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem positiveBudgetCount (budgets : List Nat)
    (positive : ∀ b ∈ budgets, 0 < b) :
    budgets.length ≤ budgets.sum := by
  induction budgets with
  | nil => simp
  | cons b budgets ih =>
    have head := positive b (by simp)
    have tail := ih (fun other hm => positive other (by simp [hm]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Positive active budgets pay for each active node. If each continuing
macro adds exactly `height` to the depth, `active.length` is the active mass
numerator with denominator `2 ^ (height * rounds)`. This theorem therefore
gives active mass at most `size * (growth / 2 ^ height) ^ rounds`. -/
theorem activeCount {growth rounds size : Nat} {initial active : List Nat}
    (schedule : Rounds growth rounds initial active)
    (initialCap : initial.sum ≤ size) (positive : ∀ b ∈ active, 0 < b) :
    active.length ≤ growth ^ rounds * size :=
  Nat.le_trans (positiveBudgetCount active positive)
    (Nat.le_trans (iteratedBudget schedule) (Nat.mul_le_mul_left _ initialCap))

/-- If each macro grows budget by at most half its depth expansion, the
active mass is at most `size / 2 ^ rounds`, with denominators cleared. -/
theorem activeMassHalves {growth rounds size : Nat} {initial active : List Nat}
    (schedule : Rounds growth rounds initial active)
    (initialCap : initial.sum ≤ size) (positive : ∀ b ∈ active, 0 < b)
    (height : Nat) (growthCap : 2 * growth ≤ 2 ^ height) :
    2 ^ rounds * active.length ≤ 2 ^ (height * rounds) * size := by
  calc
    _ ≤ 2 ^ rounds * (growth ^ rounds * size) :=
      Nat.mul_le_mul_left _ (activeCount schedule initialCap positive)
    _ = (2 * growth) ^ rounds * size := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (2 ^ height) ^ rounds * size :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left growthCap rounds)
    _ = _ := by rw [Nat.pow_mul]

/-- Numerator of the sum of charges `c_j / 2 ^ j`, with denominator
`2 ^ charges.length`. A charge can include any common external scale. -/
def accumulatedCharge : List Nat → Nat
  | [] => 0
  | charge :: later => 2 ^ (later.length + 1) * charge + accumulatedCharge later

/-- If the active mass shrinks by a factor two per round and the charge per
unit mass is bounded, the accumulated charge is at most twice the initial
bound, independent of the number of rounds. -/
theorem accumulatedChargeBound (charges : List Nat) (cap : Nat)
    (bounded : ∀ c ∈ charges, c ≤ cap) :
    accumulatedCharge charges ≤ 2 * cap * 2 ^ charges.length := by
  induction charges with
  | nil => simp [accumulatedCharge]
  | cons c later ih =>
    have head : 2 ^ (later.length + 1) * c ≤ 2 * cap * 2 ^ later.length := by
      calc
        _ ≤ 2 ^ (later.length + 1) * cap := Nat.mul_le_mul_left _ (bounded c (by simp))
        _ = _ := by
          rw [Nat.pow_succ]
          ac_rfl
    have tail := ih (fun x hx => bounded x (by simp [hx]))
    calc
      _ ≤ (2 * cap * 2 ^ later.length) + (2 * cap * 2 ^ later.length) :=
        Nat.add_le_add head tail
      _ = (2 * cap * 2 ^ later.length) * 2 := (Nat.mul_two _).symm
      _ = _ := by rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

end DecisionTreeLearning.MacroBudget
