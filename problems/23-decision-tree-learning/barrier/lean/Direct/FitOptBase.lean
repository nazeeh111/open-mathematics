import Direct.RepeatPruneTrace
import Direct.RepeatOptimizeChoice
import Direct.RepeatOptimizeTable

/-!
# Local choices for a single fit

The test rule and the cost of each constant on each face are inputs.
The optimizer checks freshness independently of the rule. A split
combines the two child costs with equal weights.
-/

open Finset
namespace Direct.Fit.Opt
open Repetition Repetition.Cut
open Repetition.Optimize (Entry select select_spec budgets mem_budgets splitEntry)

variable {I : Type}

/-- An admitted question must still be free on the current face. -/
def Allowed (ok : Face I → I → Bool) (F : Face I) (i : I) : Prop :=
  F i = none ∧ ok F i = true

section
variable [DecidableEq I] (fee : Face I → Bool → ℚ)

def score : Face I → DT I → ℚ
  | F, .leaf b => fee F b
  | F, .ask i l r =>
    (score (pin F i false) l + score (pin F i true) r) / 2

theorem score_leaf (F : Face I) (b : Bool) :
    score fee F (.leaf b) = fee F b := rfl

theorem score_ask (F : Face I) (i : I) (l r : DT I) :
    score fee F (.ask i l r) =
      (score fee (pin F i false) l + score fee (pin F i true) r) / 2 := rfl

end

section
variable (fee : Face I → Bool → ℚ) (F : Face I)

def constant (b : Bool) : Entry I := ⟨.leaf b, fee F b⟩

def stop : Entry I := select (constant fee F false) (constant fee F) [true]

theorem stop_spec :
    (∃ b, stop fee F = constant fee F b) ∧ ∀ b, (stop fee F).cost ≤ fee F b := by
  obtain ⟨picked, neg, pos⟩ := select_spec (constant fee F false) (constant fee F) [true]
  constructor
  · rcases picked with eq | ⟨b, _, eq⟩
    · exact ⟨false, eq⟩
    exact ⟨b, eq⟩
  intro b
  cases b
  · exact neg
  exact pos true List.mem_cons_self

end

variable [Fintype I] [LinearOrder I] (ok : Face I → I → Bool)

def tests (F : Face I) : List I :=
  (univ.sort (· ≤ ·)).filter fun i => decide (F i = none) && ok F i

theorem mem_tests {F : Face I} {i : I} : i ∈ tests ok F ↔ Allowed ok F i := by
  simp [tests, Allowed, mem_sort]

def options (F : Face I) (k : ℕ) : List (I × ℕ) := tests ok F ×ˢ budgets (k-1)

theorem mem_options {F : Face I} {i : I} {b k : ℕ} :
    (i,b) ∈ options ok F k ↔ Allowed ok F i ∧ 1 ≤ b ∧ b < k := by
  rw [options, List.mem_product, mem_tests, mem_budgets]
  exact and_congr_right fun _ => by omega

/-- The better constant competes with every admitted split and every
positive allocation of the available leaves to its two children. -/
def step (fee : Face I → Bool → ℚ) (F : Face I)
    (child : Face I → ℕ → Entry I) (k : ℕ) : Entry I :=
  select (stop fee F) (splitEntry F child k) (options ok F k)

end Direct.Fit.Opt
