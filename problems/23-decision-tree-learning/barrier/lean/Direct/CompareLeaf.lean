import Direct.CompareClose

/-! Addresses of extremal points in arbitrary exact decision trees. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type}
abbrev DT (I : Type) := UniformBarrier.Tree I

def addr (x : Input I) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l r => if x i then l.leaves + addr x r else addr x l

theorem addr_lt (x : Input I) (t : DT I) : addr x t < t.leaves := by
  induction t with
  | leaf b => exact Nat.zero_lt_one
  | ask i l r hl hr =>
    rw [addr,UniformBarrier.Tree.leaves]
    split <;> omega

def between (x y z : Input I) := ∀ i, x i = y i → z i = x i

theorem addr_run {x y z : Input I} {t : DT I} (same : addr x t = addr y t)
    (mid : between x y z) : t.run x = t.run z ∧ t.run z = t.run y := by
  induction t with
  | leaf b => exact ⟨rfl,rfl⟩
  | ask i l r ihl ihr =>
    have xl := addr_lt x l
    have yl := addr_lt y l
    rw [addr,addr] at same
    have eq : x i = y i := by
      cases a : x i <;> cases b : y i <;>
        simp only [a,b,if_true,Bool.false_eq_true,if_false] at same ⊢ <;> first | rfl | omega
    rw [← eq] at same
    have mz := mid i eq
    rw [UniformBarrier.Tree.run,UniformBarrier.Tree.run,UniformBarrier.Tree.run,mz,← eq]
    cases b : x i <;> simp only [b,if_true,Bool.false_eq_true,if_false] at same ⊢
    · exact ihl same
    exact ihr (Nat.add_left_cancel same)

variable [DecidableEq I]

def favorable (b : Bool) (S : Finset I) : Input I :=
  fun i => if i ∈ S then b else !b

theorem meet_between (b : Bool) (S T : Finset I) :
    between (favorable b S) (favorable b T) (favorable b (S∩T)) := by
  intro i
  by_cases l : i ∈ S <;> by_cases r : i ∈ T <;> cases b <;>
    simp [favorable,l,r]

def realizes (t : DT I) (f : Labels I) : Prop :=
    ∀ S, t.run (favorable true S) = true ↔ f S

variable [Fintype I]

theorem realizes_both {t : DT I} {f : Labels I} (h : realizes t f)
    (b : Bool) (S : Finset I) :
    t.run (favorable b S) = b ↔ phase f b S := by
  cases b
  · have e : favorable false S = favorable true (univ \ S) := by
      funext i
      by_cases u : i ∈ S <;> simp [favorable,u]
    rw [e]
    change t.run _ = false ↔ ¬ f (univ \ S)
    rw [← h]
    cases t.run (favorable true (univ \ S)) <;> simp
  exact h S

end Direct.Compare
