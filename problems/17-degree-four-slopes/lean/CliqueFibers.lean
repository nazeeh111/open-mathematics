import Std

set_option autoImplicit false

namespace DegreeFourSlopes.CliqueFibers

inductive Step
  | B
  | C

def Step.added : Step → Nat
  | .B => 2
  | .C => 3

def Step.cost : Step → Nat
  | .B => 2
  | .C => 4

def added (steps : List Step) : Nat := (steps.map Step.added).sum
def spent (steps : List Step) : Nat := (steps.map Step.cost).sum

/-- Each step is allowed only if its whole cost is still available. -/
inductive Fits : Nat → List Step → Prop
  | nil (budget : Nat) : Fits budget []
  | cons {budget : Nat} {step : Step} {steps : List Step}
      (affordable : step.cost ≤ budget)
      (rest : Fits (budget - step.cost) steps) : Fits budget (step :: steps)

theorem spent_le_budget (budget : Nat) (steps : List Step) (h : Fits budget steps) :
    spent steps ≤ budget := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons budget step steps affordable _ ih =>
    change step.cost + spent steps ≤ budget
    omega

theorem added_le_spent (steps : List Step) : added steps ≤ spent steps := by
  induction steps with
  | nil => exact Nat.le_refl 0
  | cons step steps ih =>
    change step.added + added steps ≤ step.cost + spent steps
    cases step <;> simp only [Step.added, Step.cost] <;> omega

/-- A four-site clique fiber with t exterior incidences has at most 8−t
sites after any sequence of the two budget-respecting expansions. -/
theorem skeleton_sites_le (t : Nat) (steps : List Step) (ht : t ≤ 4)
    (legal : Fits (4 - t) steps) :
    4 + added steps ≤ 8 - t := by
  have h := Nat.le_trans (added_le_spent steps) (spent_le_budget (4 - t) steps legal)
  omega

theorem skeleton_sites_le_eight (t : Nat) (steps : List Step) (ht : t ≤ 4)
    (legal : Fits (4 - t) steps) :
    4 + added steps ≤ 8 :=
  Nat.le_trans (skeleton_sites_le t steps ht legal) (Nat.sub_le _ _)

/-- A triangle cannot cross a cut whose crossing edges are a matching. -/
theorem triangle_one_side {V : Type} (adj : V → V → Prop) (side : V → Bool)
    (symm : ∀ {u v}, adj u v → adj v u)
    (matching : ∀ {v u w}, adj v u → adj v w →
      side v ≠ side u → side v ≠ side w → u = w)
    (a b c : V) (hab : adj a b) (hbc : adj b c) (hca : adj c a)
    (hneAB : a ≠ b) (hneBC : b ≠ c) (hneCA : c ≠ a) :
    side a = side b ∧ side b = side c := by
  have ha : ¬(side a ≠ side b ∧ side a ≠ side c) :=
    fun h => hneBC (matching hab (symm hca) h.1 h.2)
  have hb : ¬(side b ≠ side c ∧ side b ≠ side a) :=
    fun h => hneCA (matching hbc (symm hab) h.1 h.2)
  have hc : ¬(side c ≠ side a ∧ side c ≠ side b) :=
    fun h => hneAB (matching hca (symm hbc) h.1 h.2)
  cases ha' : side a <;> cases hb' : side b <;> cases hc' : side c <;> simp_all

end DegreeFourSlopes.CliqueFibers

#print axioms DegreeFourSlopes.CliqueFibers.skeleton_sites_le
#print axioms DegreeFourSlopes.CliqueFibers.skeleton_sites_le_eight
#print axioms DegreeFourSlopes.CliqueFibers.triangle_one_side
