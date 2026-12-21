import Direct.CompareFeasible

/-! A node can be replaced by one child at a cost of at most half its pivotal mass, in addition to the two child errors. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

def mistake (P : Pattern I) (t u : DT I) (x : Input I) : ℕ :=
  if matchesPins P x ∧ t.run x ≠ u.run x then 1 else 0

def jumps (P : Pattern I) (t : DT I) (i : I) (x : Input I) : ℕ :=
  if matchesPins P x ∧ t.run x ≠ t.run (turn i x) then 1 else 0

omit [DecidableEq I] in
theorem mistake_triangle (a b c : Bool) :
    (if a ≠ c then 1 else 0 : ℕ) ≤
      (if a ≠ b then 1 else 0 : ℕ) + (if b ≠ c then 1 else 0 : ℕ) := by
  cases a <;> cases b <;> cases c <;> decide

theorem point_charge {D : Family I} {P : Pattern I} {i : I} {u v : DT I}
    (fresh : ∀ b, (i,b) ∉ P)
    (left : feasible D (insert (i,false) P) u)
    (right : feasible D (insert (i,true) P) v)
    (t : DT I) (x : Input I) :
    mistake P t u x + mistake P t v x ≤
      (mistake P t (.ask i u v) x + mistake P t (.ask i u v) (turn i x)) + jumps P t i x := by
  have a := independent u left (mem_insert_self _ _)
    (show ∀ j, j ≠ i → turn i x j = x j from fun _ ne => other_bit ne _)
  have b := independent v right (mem_insert_self _ _)
    (show ∀ j, j ≠ i → turn i x j = x j from fun _ ne => other_bit ne _)
  simp only [mistake,jumps,subset_case fresh,Tree.run,turned,a,b]
  by_cases h : matchesPins P x
  · simp only [h,true_and]
    cases c : x i <;> simp only [c,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    · have e := mistake_triangle (t.run x) (t.run (turn i x)) (v.run x)
      omega
    have e := mistake_triangle (t.run x) (t.run (turn i x)) (u.run x)
    omega
  simp only [h,false_and,if_false,le_refl]

variable [Fintype I]

def errors (P : Pattern I) (t u : DT I) := ∑ x, mistake P t u x

theorem pay_split (P : Pattern I) (i : I) (l r u v : DT I) :
    errors P (.ask i l r) (.ask i u v) =
      errors (insert (i,false) P) l u + errors (insert (i,true) P) r v := by
  unfold errors
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases b : x i <;> simp [mistake,Tree.run,branch_case,b]

theorem spread (P : Pattern I) (t : DT I) (i : I) :
    (∑ x, jumps P t i x) = (active t i P).card := by
  unfold jumps
  rw [sum_boole]
  rfl

end Direct.Compare
