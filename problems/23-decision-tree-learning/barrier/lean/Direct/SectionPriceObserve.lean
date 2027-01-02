import Direct.SectionPriceMean
import Direct.RepeatCutBatch

/-!
# Reading a masked section by decision trees

For a fixed completion `x`, each original query becomes a flag query
followed, when necessary, by a value query. This produces at most three
copies of child subtrees at each level. A guard tests the required mask
bits. Two guarded trees detect a nonconstant monotone section by comparing
the two extreme internal assignments.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune Direct.Repetition.Cut
namespace Direct.Section.Price

variable {I : Type}

/-- The tree over mask bits for a fixed completion. -/
def observe (x : Input I) : DT I → DT (I ⊕ I)
  | .leaf a => .leaf a
  | .ask i l r =>
    let left := observe x l
    let right := observe x r
    .ask (.inl i) (if x i then right else left) (.ask (.inr i) left right)

theorem observe_run (x : Input I) (t : DT I) (z : Input (I ⊕ I)) :
    (observe x t).run z = masked t.run z x := by
  induction t with
  | leaf => rfl
  | ask i l r ihl ihr =>
    cases h : z (.inl i) <;> cases g : x i <;>
      simp [observe, Tree.run, ihl, ihr, masked, applyMask, h, g]

theorem observe_leaves (x : Input I) (t : DT I) :
    (observe x t).leaves ≤ 3 ^ depth t := by
  induction t with
  | leaf => simp [observe, Tree.leaves, depth]
  | ask i l r ihl ihr =>
    have left := ihl.trans (Nat.pow_le_pow_right (by decide) (le_max_left (depth l) (depth r)))
    have right := ihr.trans (Nat.pow_le_pow_right (by decide) (le_max_right (depth l) (depth r)))
    cases h : x i <;> simp [observe, Tree.leaves, depth, h, pow_succ] <;> omega

/-- A mismatch at any required mask bit forces a common negative answer. -/
def guard (a : Input I) (t : DT I) : List I → DT I
  | [] => t
  | i :: rest =>
    if a i then .ask i (.leaf false) (guard a t rest)
    else .ask i (guard a t rest) (.leaf false)

theorem guard_leaves (a : Input I) (t : DT I) (order : List I) :
    (guard a t order).leaves = order.length + t.leaves := by
  induction order with
  | nil => simp [guard]
  | cons i rest ih => cases h : a i <;> simp [guard, h, Tree.leaves, ih] <;> omega

variable [DecidableEq I]

theorem guard_run (a z : Input I) (t : DT I) (order : List I) :
    (guard a t order).run z =
      if (∀ i ∈ order.toFinset, z i = a i) then t.run z else false := by
  induction order with
  | nil => simp [guard]
  | cons i rest ih =>
    cases h : a i <;> cases g : z i <;>
      simp [guard, h, g, Tree.run, ih, Finset.forall_mem_insert]

theorem active_extremes {f : Event I} (up : Monotone f) (B : Finset I) (x : Input I) :
    Active f B x ↔
      f (splice B (fun _ => false) x) ≠ f (splice B (fun _ => true) x) := by
  refine ⟨?_, fun h => ⟨_, _, h⟩⟩
  rintro ⟨u, v, ne⟩ eq
  have const (y : Input I) :
      f (splice B (fun _ => false) x) = f (splice B y x) := by
    apply le_antisymm
    · apply up
      intro i
      by_cases h : i ∈ B <;> simp [splice, h]
    rw [eq]
    apply up
    intro i
    by_cases h : i ∈ B <;> simp [splice, h]
  exact ne ((const u).symm.trans (const v))

/-- A tree computing one endpoint after the required-bit test. -/
noncomputable def endpointTree (t : DT I) (A B : Finset I) (w x : Input I) (v : Bool) :=
  guard (desired A w) (observe (splice B (fun _ => v) x) t) (coordinates A B).toList

theorem endpointTree_leaves {A B : Finset I} {ℓ b d : ℕ} {t : DT I}
    (pins : A.card ≤ ℓ) (size : B.card ≤ b) (shallow : depth t ≤ d)
    (w x : Input I) (v : Bool) :
    (endpointTree t A B w x v).leaves ≤ 2 * ℓ + b + 3 ^ d := by
  rw [endpointTree, guard_leaves, length_toList]
  exact Nat.add_le_add (coordinates_le pins size)
    ((observe_leaves _ _).trans (Nat.pow_le_pow_right (by decide) shallow))

theorem endpoints_disagree [Fintype I] (t : DT I) (up : Monotone t.run) (A B : Finset I)
    (w x : Input I) (z : Input (I ⊕ I)) :
    disagree ((endpointTree t A B w x false).run z) ((endpointTree t A B w x true).run z) =
      mark A B w z * activeBit (masked t.run z) B x := by
  simp only [endpointTree, guard_run, toList_toFinset, observe_run, mark, mem_required,
    Agrees, activeBit, active_extremes (masked_mono up z)]
  by_cases h : ∀ i ∈ coordinates A B, z i = desired A w i
  · simp only [if_pos h, disagree, one_mul]
  · simp only [if_neg h, disagree, ne_eq, not_true_eq_false, if_false, zero_mul]

end Direct.Section.Price
