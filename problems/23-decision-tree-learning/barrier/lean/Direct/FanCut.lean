import Direct.FanLens

/-! Truncate a literal decision tree and dominate each erroneous input by a discounted path. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}
abbrev DT (I : Type) := UniformBarrier.Tree I

def trim : ℕ → DT I → DT I
  | _, .leaf a => .leaf a
  | 0, .ask _ _ _ => .leaf false
  | n+1, .ask i l r => .ask i (trim n l) (trim n r)

theorem trim_size (t : DT I) (n : ℕ) : (trim n t).leaves ≤ 2^n := by
  induction t generalizing n with
  | leaf b => simpa only [trim,UniformBarrier.Tree.leaves] using
      (one_le_pow₀ (show 1 ≤ (2:ℕ) by decide) (n := n))
  | ask i l r hl hr =>
    cases n with
    | zero => simp [trim,UniformBarrier.Tree.leaves]
    | succ n =>
      rw [trim,UniformBarrier.Tree.leaves,pow_succ]
      have := hl n
      have := hr n
      omega

def fee (b x : Bool) : ℕ := if b = x then 1 else 0

def count (high x : Input I) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l r => fee (high i) (x i) + (if x i then count high x r else count high x l)

/-- Discount each charged answer by a factor of two. Only paths
reaching the specified depth contribute. -/
def stake (high x : Input I) : ℕ → DT I → ℚ
  | 0, _ => 1
  | _+1, .leaf _ => 0
  | n+1, .ask i l r =>
    (1/2:ℚ)^(fee (high i) (x i)) *
      (if x i then stake high x n r else stake high x n l)

theorem stake_pos (high x : Input I) (n : ℕ) (t : DT I) :
    0 ≤ stake high x n t := by
  induction n generalizing t with
  | zero => simp [stake]
  | succ n ih =>
    cases t with
    | leaf b => simp [stake]
    | ask i l r =>
      rw [stake]
      exact mul_nonneg (by positivity) (by split <;> apply ih)

theorem stake_bad (high x : Input I) (n : ℕ) (t : DT I)
    (bad : (trim n t).run x ≠ t.run x) :
    (1/2:ℚ)^(count high x t) ≤ stake high x n t := by
  induction n generalizing t with
  | zero =>
    rw [stake]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  | succ n ih =>
    cases t with
    | leaf b => exact False.elim (bad rfl)
    | ask i l r =>
      rw [trim,UniformBarrier.Tree.run,UniformBarrier.Tree.run] at bad
      rw [count,pow_add,stake]
      exact mul_le_mul_of_nonneg_left (by
        cases h : x i <;> simp only [h,Bool.false_eq_true,if_false,if_true] at bad ⊢
        · exact ih l bad
        exact ih r bad) (by positivity)

def avoids (i : I) : DT I → Prop
  | .leaf _ => True
  | .ask j l r => i ≠ j ∧ avoids i l ∧ avoids i r

def fresh : DT I → Prop
  | .leaf _ => True
  | .ask i l r => avoids i l ∧ avoids i r ∧ fresh l ∧ fresh r

variable [DecidableEq I]

def toggle (i : I) (x : Input I) : Input I :=
  Function.update x i (!(x i))

theorem twice (i : I) (x : Input I) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

theorem independent (i : I) (t : DT I) (no : avoids i t)
    (high x : Input I) (n : ℕ) :
    stake high (toggle i x) n t = stake high x n t := by
  induction n generalizing t with
  | zero => simp [stake]
  | succ n ih =>
    cases t with
    | leaf b => simp [stake]
    | ask j l r =>
      rw [avoids] at no
      have off : toggle i x j = x j := Function.update_of_ne (Ne.symm no.1) _ _
      rw [stake,stake,off,ih r no.2.2,ih l no.2.1]

/-- Record these reductions in the defining module. This also shares
Lean's generated equations across all consumers in kernel replay. -/
theorem charge_agrees (b : Bool) : fee b b = 1 := by
  simp [fee]

omit [DecidableEq I] in
theorem fresh_literal (i : I) (b : Bool) :
    fresh (UniformBarrier.Tree.ask i (.leaf b) (.leaf (!b))) := by
  simp [fresh,avoids]

end Direct.Fan
