import Direct.RepeatOptimize

/-!
# Enforcing a hard bound on the number of distinct faces

A level is built by scanning proposed children. A repeated child costs
nothing. Adding a new one beyond the remaining allowance returns failure.
There is no intermediate list of all proposed children. Each recursive
call receives the allowance left after charging the current level.
-/

open Finset UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {A B W : Type}

/-- Once the allowance runs out, failure propagates through the scan. -/
private def recordFace [DecidableEq A] (cap : ℕ) (x : A) : Option (List A) → Option (List A)
  | none => none
  | some xs =>
    if x ∈ xs then some xs else if xs.length + 1 ≤ cap then some (x :: xs) else none

private theorem record_spec [DecidableEq A] (cap : ℕ) (xs : List A) :
    xs.foldr (recordFace cap) (some []) =
      if xs.dedup.length ≤ cap then some xs.dedup else none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, ih]
    by_cases seen : a ∈ xs.dedup
    · rw [List.dedup_cons_of_mem' seen]
      split <;> simp [recordFace, seen]
    rw [List.dedup_cons_of_not_mem' seen, List.length_cons]
    by_cases below : xs.dedup.length ≤ cap
    · simp only [if_pos below, recordFace, if_neg seen]
    have over : ¬ xs.dedup.length + 1 ≤ cap := by omega
    simp only [if_neg below, if_neg over, recordFace]

private theorem fold_flat (f : A → List B) (g : B → W → W) (xs : List A) (z : W) :
    (xs.flatMap f).foldr g z = xs.foldr (fun x tail => (f x).foldr g tail) z := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, List.foldr_append, List.foldr_cons, ih]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (P : Problem I J)

/-- The two nested scans insert children directly into the next list. -/
def expandWithin (X : List (Face I)) (cap : ℕ) : Option (List (Face I)) :=
  X.foldr (fun F tail => (tests P F).foldr (fun i acc =>
    recordFace cap (pin F i false) (recordFace cap (pin F i true) acc)) tail) (some [])

theorem expandWithin_eq (X : List (Face I)) (cap : ℕ) :
    expandWithin P X cap =
      if (expand P X).length ≤ cap then some (expand P X) else none := by
  have h := record_spec cap (X.flatMap fun F =>
    (tests P F).flatMap fun i => [pin F i false, pin F i true])
  simp only [fold_flat, List.foldr_cons, List.foldr_nil] at h
  exact h

/-- A failure at any level prevents filling all earlier tables. -/
def guardedTable (s : ℕ) : ℕ → List (Face I) → ℕ → Option (Table I)
  | 0, X, cap =>
    if X.length ≤ cap then some (fill X s (fun F _ => stop P F)) else none
  | d+1, X, cap =>
    if X.length ≤ cap then
      let left := cap - X.length
      match expandWithin P X left with
      | none => none
      | some Y => (guardedTable s d Y left).map fun below =>
          fill X s (fun F k => step P F (readEntry below) k)
    else none

/-- The full count is used only in the proof. -/
def visits : ℕ → List (Face I) → ℕ
  | 0, X => X.length
  | d+1, X => X.length + visits d (expand P X)

theorem visits_ge (d : ℕ) (X : List (Face I)) : X.length ≤ visits P d X := by
  cases d <;> simp [visits]

theorem guardedTable_eq (s d : ℕ) (X : List (Face I)) (cap : ℕ) :
    guardedTable P s d X cap =
      if visits P d X ≤ cap then some (table P s d X) else none := by
  induction d generalizing X cap with
  | zero => rw [guardedTable, visits, table]
  | succ d ih =>
    rw [guardedTable, visits, table]
    have le := visits_ge P d (expand P X)
    by_cases ok : X.length + visits P d (expand P X) ≤ cap
    · have here : X.length ≤ cap := by omega
      have next : (expand P X).length ≤ cap - X.length := by omega
      have lower : visits P d (expand P X) ≤ cap - X.length := by omega
      simp only [if_pos here, expandWithin_eq, if_pos next, ih, if_pos lower, if_pos ok]
      rfl
    rw [if_neg ok]
    by_cases here : X.length ≤ cap
    · have lower : ¬ visits P d (expand P X) ≤ cap - X.length := by omega
      by_cases next : (expand P X).length ≤ cap - X.length
      · simp only [if_pos here, expandWithin_eq, if_pos next, ih, if_neg lower]
        rfl
      simp only [if_pos here, expandWithin_eq, if_neg next]
    rw [if_neg here]

private theorem visits_prefix (n d : ℕ) :
    (∑ j ∈ range n, (frontier P j).length) + visits P d (frontier P n) =
      ∑ j ∈ range (n+d+1), (frontier P j).length := by
  induction d generalizing n with
  | zero => rw [visits, Nat.add_zero, sum_range_succ]
  | succ d ih =>
    calc
      _ = (∑ j ∈ range (n+1), (frontier P j).length) +
          visits P d (frontier P (n+1)) := by
        rw [sum_range_succ, visits, frontier, Nat.add_assoc]
      _ = _ := by rw [ih (n+1), show n+1+d+1 = n+(d+1)+1 by omega]

theorem visits_dictionary :
    visits P P.D [blank] = (Ledger.dictionary (Allowed P)).card := by
  simpa only [frontier, range_zero, sum_empty, zero_add, total_faces]
    using visits_prefix P 0 P.D

/-- Overflow is equivalent to having more reachable faces than the cap.
If the scan finishes, it yields the same table as the unrestricted search. -/
theorem guarded_root (s cap : ℕ) :
    guardedTable P s P.D [blank] cap =
      if (Ledger.dictionary (Allowed P)).card ≤ cap then some (table P s P.D [blank])
      else none := by
  rw [guardedTable_eq, visits_dictionary]

end Direct.Repetition.Optimize
