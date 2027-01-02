import Direct.SectionFitCache

/-!
# Executing an adaptive computation from a certificate cache

Given a procedure and a list of labels sufficient to replay its answer,
run the list generator first on the cache's own prediction. If a needed
label is missing, obtain one new certificate and restart. If no label
is missing, the prediction gives exactly the desired answer. Only the
certificate requests ever see the membership oracle.

The bound here counts membership calls. Work on intermediate cache
predictions requires its own analysis, since these predictions need
not satisfy promises made about the target.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Direct.Section.Fit.Cache Repetition.Cut

variable {I : Type} {α : Type} [Fintype I] {K : Store I} {x : Input I}
    {ask : (Input I → Bool) → List (Input I)} {policy : (Input I → Bool) → α}
    {f g : Input I → Bool} {n : ℕ}

/-- A request list may depend on the trial function. Agreement on the
listed words suffices for the answer to be unchanged. -/
def Replays (ask : (Input I → Bool) → List (Input I)) (policy : (Input I → Bool) → α) : Prop :=
  ∀ f g, (∀ x ∈ ask f, f x = g x) → policy f = policy g

def missing (K : Store I) : List (Input I) → Option (Input I)
  | [] => none
  | y :: ys => if known K y then missing K ys else some y

theorem missing_none {L : List (Input I)} (none : missing K L = Option.none) :
    ∀ x ∈ L, known K x = true := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    rw [missing] at none
    split at none
    · rename_i hit
      intro x mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact hit
      exact ih none x old
    contradiction

theorem missing_some {L : List (Input I)} (found : missing K L = some x) :
    known K x ≠ true := by
  induction L with
  | nil => contradiction
  | cons y ys ih =>
    rw [missing] at found
    split at found
    · exact ih found
    · rename_i miss
      cases found
      exact miss

theorem rows_limit (t : DT I) (ok : Valid t.run K) : K.rows.length ≤ t.leaves := by
  have bound := ok.limit t
  rw [ok.count] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.succ_pos _)

variable [LinearOrder I]

theorem row_grows (f : Input I → Bool) (miss : known K x ≠ true) :
    (issue f K x).rows.length = K.rows.length + 1 := by
  rw [issue, if_neg miss]
  rfl

theorem full_cache (t : DT I) (up : Monotone t.run) (ok : Valid t.run K)
    (full : t.leaves ≤ K.rows.length) : value K = t.run := by
  funext x
  apply ok.correct up
  by_contra miss
  have bound := rows_limit t (ok.issue_spec up x).1
  rw [row_grows _ miss] at bound
  omega

def drive (ask : (Input I → Bool) → List (Input I)) (policy : (Input I → Bool) → α)
    (f : Input I → Bool) : ℕ → Store I → α × List (Input I)
  | 0, K => (policy (value K), K.calls)
  | n+1, K =>
    match missing K (ask (value K)) with
    | none => (policy (value K), K.calls)
    | some x => drive ask policy f n (issue f K x)

def execute (ask : (Input I → Bool) → List (Input I)) (policy : (Input I → Bool) → α)
    (s : ℕ) (f : Input I → Bool) : α × List (Input I) :=
  drive ask policy f s ⟨[], []⟩

theorem drive_correct (replay : Replays ask policy) (t : DT I) (up : Monotone t.run)
    (ok : Valid t.run K) (fuel : t.leaves ≤ K.rows.length + n) :
    (drive ask policy t.run n K).1 = policy t.run := by
  induction n generalizing K with
  | zero => rw [drive, full_cache t up ok fuel]
  | succ n ih =>
    rw [drive]
    cases found : missing K (ask (value K)) with
    | none =>
      exact replay (value K) t.run fun x mem => ok.correct up (missing_none found x mem)
    | some x =>
      apply ih (ok.issue_spec up x).1
      rw [row_grows _ (missing_some found)]
      omega

theorem execute_correct (replay : Replays ask policy) (t : DT I) (up : Monotone t.run)
    (size : t.leaves ≤ n) : (execute ask policy n t.run).1 = policy t.run :=
  drive_correct replay t up (show Valid t.run ⟨[], []⟩ from
    ⟨by simp, by simp, by simp⟩) (by simpa using size)

omit [Fintype I] in
private theorem shrink_length (f : Input I → Bool) (v : Bool) (xs : List I) (x : Input I) :
    (shrink f v xs x).2.length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons i is ih => simp only [shrink, List.length_cons, ih]

theorem issue_cost (f : Input I → Bool) (K : Store I) (x : Input I) :
    (issue f K x).calls.length ≤ (Fintype.card I + 1) + K.calls.length := by
  rw [issue]
  split
  · exact Nat.le_add_left _ _
  simp only [List.length_append, List.length_cons, shrink_length, length_sort, card_univ, le_rfl]

theorem drive_cost (ask : (Input I → Bool) → List (Input I)) (policy : (Input I → Bool) → α)
    (f : Input I → Bool) (n : ℕ) (K : Store I) :
    (drive ask policy f n K).2.length ≤ (Fintype.card I + 1)*n + K.calls.length := by
  induction n generalizing K with
  | zero => simp [drive]
  | succ n ih =>
    rw [drive]
    split
    · exact Nat.le_add_left _ _
    · rename_i x _
      refine (ih _).trans ?_
      rw [Nat.mul_succ, Nat.add_assoc]
      exact Nat.add_le_add_left (issue_cost f K x) _

/-- Even an oracle outside the promise cannot exceed the call limit. -/
theorem execute_cost (ask : (Input I → Bool) → List (Input I)) (policy : (Input I → Bool) → α)
    (n : ℕ) (f : Input I → Bool) :
    (execute ask policy n f).2.length ≤ (Fintype.card I + 1)*n :=
  drive_cost ask policy f n ⟨[], []⟩

theorem old_calls (x : Input I) (mem : x ∈ K.calls) :
    x ∈ (drive ask policy f n K).2 := by
  induction n generalizing K with
  | zero => exact mem
  | succ n ih =>
    rw [drive]
    split
    · exact mem
    · apply ih
      rw [issue]
      split
      · exact mem
      exact List.mem_append_right _ mem

theorem drive_congr (agree : ∀ y ∈ (drive ask policy f n K).2, f y = g y) :
    drive ask policy f n K = drive ask policy g n K := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    rw [drive] at agree
    rw [drive, drive]
    cases a : missing K (ask (value K)) with
    | none => rfl
    | some x =>
      rw [a] at agree
      have same : issue f K x = issue g K x := issue_congr g (fun y mem =>
        agree y (old_calls (K := issue f K x) y mem))
      exact (ih (K := issue f K x) agree).trans (congrArg (drive ask policy g n) same)

theorem execute_congr (agree : ∀ y ∈ (execute ask policy n f).2, f y = g y) :
    execute ask policy n f = execute ask policy n g := drive_congr agree

end Direct.Section.Skip
