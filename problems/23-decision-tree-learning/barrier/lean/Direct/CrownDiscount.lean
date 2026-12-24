import Direct.FanBounded
import Direct.CrownLedger
import Direct.CrownTree
import Mathlib.Tactic.Linarith

/-! Adaptive predictions through a finite horizon and the uniform loss at a fresh test. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Fan

variable {I : Type}

/-- Up to n more probes we can predict while risking at most k mistakes.
At the horizon the exact tree may continue arbitrarily. -/
inductive Predict : ℕ → ℕ → Fan.DT I → Prop
  | cutoff (k : ℕ) (t : Fan.DT I) : Predict 0 k t
  | leaf (n k : ℕ) (b : Bool) : Predict n k (.leaf b)
  | ask {n k : ℕ} {i : I} {l r : Fan.DT I} {a c : ℕ}
      (low : Predict n a l) (high : Predict n c r)
      (bound : (a+1 ≤ k ∧ c ≤ k) ∨ (a ≤ k ∧ c+1 ≤ k)) :
      Predict (n+1) k (.ask i l r)

theorem disjoint_run {i : I} {x y : Input I} {t : Fan.DT I} (un : avoids i t)
    (p : ∀ j, i ≠ j → x j = y j) : t.run x = t.run y := by
  induction t with
  | leaf => rfl
  | ask j l r a b =>
    rw [avoids] at un
    rw [UniformBarrier.Tree.run,UniformBarrier.Tree.run,p j un.1,a un.2.1,b un.2.2]

theorem avoids_trim (i : I) (n : ℕ) (t : Fan.DT I) (h : avoids i t) :
    avoids i (trim n t) := by
  induction t generalizing n with
  | leaf => simp [trim,avoids]
  | ask j l r a b =>
    rw [avoids] at h
    cases n
    · simp [trim,avoids]
    rw [trim,avoids]
    exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

variable [DecidableEq I] [Fintype I]

theorem loss_split {i : I} {l r : Fan.DT I} (h : fresh (.ask i l r)) (n : ℕ) :
    2 * loss (trim (n+1) (.ask i l r)) (.ask i l r) =
      loss (trim n l) l + loss (trim n r) r := by
  rw [fresh] at h
  let d := fun (t : Fan.DT I) (x : Input I) =>
    if (trim n t).run x = t.run x then (0:ℚ) else 1
  have swap (t : Fan.DT I) (off : avoids i t) (x : Input I) : d t (toggle i x) = d t x := by
    have p : ∀ j, i ≠ j → toggle i x j = x j :=
      fun _ ne => Function.update_of_ne (Ne.symm ne) _ _
    simp only [d,disjoint_run (avoids_trim i n t off) p,disjoint_run off p]
  let err := fun (x : Input I) => if x i then d r x else d l x
  have val : loss (trim (n+1) (.ask i l r)) (.ask i l r) = ∑ x, err x := by
    apply sum_congr rfl
    intro x _
    cases a : x i <;> simp [err,d,trim,UniformBarrier.Tree.run,a]
  let e : Input I ≃ Input I := ⟨toggle i,toggle i,twice i,twice i⟩
  have eq : ∑ x, err (toggle i x) = ∑ x, err x := Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val,two_mul]
  conv_lhs => rhs; rw [← eq]
  change _ = (∑ x, d l x) + (∑ x, d r x)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have p : toggle i x i = !(x i) := Function.update_self ..
  cases a : x i <;> simp [err,swap l h.1,swap r h.2.1,a,p,add_comm]

end Direct.Crown
