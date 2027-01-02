import Direct.SectionSpliceSearch

/-!
# Materializing the evolving partition

A partition is mathematically a map from coordinates to blocks.
The implementation stores one row per coordinate and rebuilds the table
after each merge. Looking up a block therefore never replays old merges.
-/

open Finset
namespace Direct.Section.Splice

abbrev Table (I : Type) := List (I × Finset I)

variable {I : Type} [DecidableEq I]

def tabulate (order : List I) (P : I → Finset I) : Table I :=
  order.map fun i => (i, P i)

def lookup : Table I → I → Finset I
  | [], _ => ∅
  | (j, C) :: rest, i => if i = j then C else lookup rest i

theorem lookup_row {i : I} {order : List I} (hi : i ∈ order) (P : I → Finset I) :
    lookup (tabulate order P) i = P i := by
  induction order with
  | nil => simp at hi
  | cons j xs ih =>
    by_cases eq : i = j
    · simp [tabulate, lookup, eq]
    have rest := (List.mem_cons.mp hi).resolve_left eq
    simpa [tabulate, lookup, eq] using ih rest

def build (q : Query I) (order : List I) : ℕ → Table I → Table I
  | 0, T => T
  | k+1, T =>
    match scan q order (lookup T) order with
    | none => T
    | some ij => build q order k (tabulate order (merge (lookup T) ij.1 ij.2))

variable [Fintype I] {order : List I}

theorem lookup_tabulate (all : order.toFinset = univ) (P : I → Finset I) :
    lookup (tabulate order P) = P :=
  funext fun i => lookup_row (List.mem_toFinset.mp (all.symm ▸ mem_univ i)) P

theorem lookup_build (q : Query I) (all : order.toFinset = univ) (k : ℕ) (T : Table I) :
    lookup (build q order k T) = search q order k (lookup T) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [build, search]
    cases scan q order (lookup T) order with
    | none => rfl
    | some ij => simp only [ih, lookup_tabulate all]

def table (q : Query I) (order : List I) : Table I :=
  build q order (Fintype.card I - 1) (tabulate order fun i => {i})

theorem lookup_table (q : Query I) (all : order.toFinset = univ) :
    lookup (table q order) = discover q order := by
  rw [table, lookup_build q all, lookup_tabulate all, discover]

theorem table_factors {E : Event I} {q : Query I} (exactQ : Exact E q)
    (all : order.toFinset = univ) : Factors E (lookup (table q order)) := by
  rw [lookup_table q all]
  exact discover_factors exactQ all

end Direct.Section.Splice
