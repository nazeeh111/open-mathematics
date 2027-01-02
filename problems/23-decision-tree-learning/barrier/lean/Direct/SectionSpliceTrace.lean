import Direct.SectionSpliceTable

/-!
# Query transcripts for the partition search

A transcript records the mask questions up to each stopping point. Any
other oracle giving the same answers there yields the same final table.
The length bound counts every repeated question, even when two coordinates
represent the same block.
-/

open Finset
namespace Direct.Section.Splice

abbrev Trace (I : Type) := List (Finset I × Finset I)

variable {I : Type} [DecidableEq I] {q r : Query I} {C M : Finset I}
    {xs order : List I} {T : Table I} {P : I → Finset I}

def Same (q r : Query I) (Q : Trace I) := ∀ t ∈ Q, q t.1 t.2 = r t.1 t.2

omit [DecidableEq I] in
theorem Same.left {X Y : Trace I} (h : Same q r (X ++ Y)) : Same q r X :=
  fun t ht => h t (List.mem_append_left _ ht)

omit [DecidableEq I] in
theorem Same.right {X Y : Trace I} (h : Same q r (X ++ Y)) : Same q r Y :=
  fun t ht => h t (List.mem_append_right _ ht)

def seekTrace (q : Query I) (C : Finset I) : Finset I → List I → Trace I
  | _, [] => []
  | M, j :: rest =>
    (C, insert j M) :: if q C (insert j M) then [] else seekTrace q C (insert j M) rest

theorem seek_length (q : Query I) (C M : Finset I) (xs : List I) :
    (seekTrace q C M xs).length ≤ xs.length := by
  induction xs generalizing M with
  | nil => exact le_rfl
  | cons i xs ih =>
    simp only [seekTrace, List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

theorem seek_replay (h : Same q r (seekTrace q C M xs)) :
    seek q C M xs = seek r C M xs := by
  induction xs generalizing M with
  | nil => rfl
  | cons i xs ih =>
    rw [seekTrace] at h
    have eq : q C (insert i M) = r C (insert i M) := h _ List.mem_cons_self
    rw [seek, seek, ← eq]
    by_cases yes : q C (insert i M) = true
    · rw [if_pos yes, if_pos yes]
    rw [if_neg yes, if_neg yes]
    rw [if_neg yes] at h
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

def scanTrace (q : Query I) (order : List I) (P : I → Finset I) : List I → Trace I
  | [] => []
  | i :: rest =>
    seekTrace q (P i) ∅ order ++
      match seek q (P i) ∅ order with
      | some _ => []
      | none => scanTrace q order P rest

theorem scan_length (q : Query I) (order : List I) (P : I → Finset I) (xs : List I) :
    (scanTrace q order P xs).length ≤ xs.length * order.length := by
  induction xs with
  | nil => simp [scanTrace]
  | cons i xs ih =>
    rw [scanTrace, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    cases seek q (P i) ∅ order with
    | some _ => exact Nat.add_le_add (Nat.zero_le _) (seek_length _ _ _ _)
    | none => exact Nat.add_le_add ih (seek_length _ _ _ _)

theorem scan_replay (h : Same q r (scanTrace q order P xs)) :
    scan q order P xs = scan r order P xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [scanTrace] at h
    have tail := h.right
    rw [scan, scan, ← seek_replay h.left]
    cases ask : seek q (P i) ∅ order with
    | some _ => rfl
    | none =>
      rw [ask] at tail
      exact ih tail

def buildTrace (q : Query I) (order : List I) : ℕ → Table I → Trace I
  | 0, _ => []
  | k+1, T =>
    scanTrace q order (lookup T) order ++
      match scan q order (lookup T) order with
      | none => []
      | some ij => buildTrace q order k (tabulate order (merge (lookup T) ij.1 ij.2))

theorem build_length (q : Query I) (order : List I) (k : ℕ) (T : Table I) :
    (buildTrace q order k T).length ≤ k * order.length^2 := by
  induction k generalizing T with
  | zero => simp [buildTrace]
  | succ k ih =>
    rw [buildTrace, List.length_append, Nat.succ_mul, Nat.add_comm, sq]
    simp only [sq] at ih
    cases scan q order (lookup T) order with
    | none => exact Nat.add_le_add (Nat.zero_le _) (scan_length _ _ _ _)
    | some _ => exact Nat.add_le_add (ih _) (scan_length _ _ _ _)

theorem build_replay {k : ℕ} (h : Same q r (buildTrace q order k T)) :
    build q order k T = build r order k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [buildTrace] at h
    have tail := h.right
    rw [build, build, ← scan_replay h.left]
    cases ask : scan q order (lookup T) order with
    | none => rfl
    | some ij =>
      rw [ask] at tail
      exact ih tail

variable [Fintype I]

def transcript (q : Query I) (order : List I) :=
  buildTrace q order (Fintype.card I - 1) (tabulate order (fun i => {i}))

theorem table_replay (h : Same q r (transcript q order)) : table q order = table r order :=
  build_replay h

theorem transcript_length (q : Query I) (order : List I) :
    (transcript q order).length ≤ (Fintype.card I - 1) * order.length^2 :=
  build_length _ _ _ _

theorem transcript_bound (q : Query I) (fresh : order.Nodup) :
    (transcript q order).length ≤ (Fintype.card I - 1) * (Fintype.card I)^2 := by
  have le : order.length ≤ Fintype.card I := by
    rw [← List.toFinset_card_of_nodup fresh]
    exact card_le_univ _
  exact (transcript_length q order).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

end Direct.Section.Splice
