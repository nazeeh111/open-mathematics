import Direct.RepeatOptimizeTable

/-!
# Which entries the recurrence fills

Each list passed to the recursive call contains exactly the reachable
faces of one width, with no duplicates. Summing the lengths of the
computed tables thus counts s entries per reachable face. This counts
entries, independently of the cost of lookup in a list.
-/

open Finset UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (P : Problem I J)

def frontier : ℕ → List (Face I)
  | 0 => [blank]
  | n+1 => expand P (frontier n)

theorem frontier_nodup (n : ℕ) : (frontier P n).Nodup := by
  cases n with
  | zero => simp [frontier]
  | succ n =>
    rw [frontier, expand]
    exact List.nodup_dedup _

theorem frontier_subset {F : Face I} {n : ℕ} (mem : F ∈ frontier P n) :
    F ∈ Ledger.dictionary (Allowed P) ∧ Prune.width F = n := by
  induction n generalizing F with
  | zero =>
    rw [frontier, List.mem_singleton] at mem
    subst F
    exact ⟨Ledger.root_mem _, Prune.width_blank⟩
  | succ n ih =>
    rw [frontier, mem_expand] at mem
    obtain ⟨G, old, i, pass, b, rfl⟩ := mem
    obtain ⟨here, size⟩ := ih old
    exact ⟨Ledger.child_mem here pass b, by rw [Prune.width_pin (free_of_allowed P pass), size]⟩

theorem reached_frontier {F : Face I} (arr : Ledger.Reachable (Allowed P) F) :
    F ∈ frontier P (Prune.width F) ∧ Prune.width F ≤ P.D := by
  induction arr with
  | root => simp [Prune.width_blank, frontier]
  | @step G i b _ pass ih =>
    rw [Prune.width_pin (free_of_allowed P pass), frontier, mem_expand]
    exact ⟨⟨G, ih.1, i, pass, b, rfl⟩, pass.width⟩

theorem frontier_eq (n : ℕ) :
    (frontier P n).toFinset =
      (Ledger.dictionary (Allowed P)).filter (fun F => Prune.width F = n) := by
  ext F
  rw [List.mem_toFinset, mem_filter]
  refine ⟨frontier_subset P, ?_⟩
  rintro ⟨mem, rfl⟩
  exact (reached_frontier P (Ledger.mem_dictionary.mp mem)).1

theorem total_faces :
    (∑ n ∈ range (P.D+1), (frontier P n).length) =
      (Ledger.dictionary (Allowed P)).card := by
  have all : (Ledger.dictionary (Allowed P)).filter
      (fun F => Prune.width F ∈ range (P.D+1)) = Ledger.dictionary (Allowed P) := by
    refine filter_true_of_mem fun F mem => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (reached_frontier P (Ledger.mem_dictionary.mp mem)).2
  have count := sum_card_fiberwise_eq_card_filter
    (Ledger.dictionary (Allowed P)) (range (P.D+1)) Prune.width
  rw [all] at count
  refine (sum_congr rfl fun n _ => ?_).trans count
  rw [← List.toFinset_card_of_nodup (frontier_nodup P n), frontier_eq]

/-- The next list of faces is precisely the one used by the recursive call. -/
theorem level_step (s : ℕ) {n : ℕ} (short : n < P.D) :
    table P s (P.D-n) (frontier P n) =
      fill (frontier P n) s (fun F k =>
        step P F (readEntry (table P s (P.D-(n+1)) (frontier P (n+1)))) k) := by
  rw [show P.D-n = P.D-(n+1)+1 by omega, table, frontier]

theorem table_length (s d : ℕ) (X : List (Face I)) :
    (table P s d X).length = X.length * s := by
  cases d <;> simp only [table, fill, List.length_map, List.length_product,
    budgets, List.length_range']

/-- Exact count of table entries across all levels, including terminal faces. -/
theorem cell_count (s : ℕ) :
    (∑ n ∈ range (P.D+1), (table P s (P.D-n) (frontier P n)).length) =
      (Ledger.dictionary (Allowed P)).card * s := by
  simp only [table_length, ← sum_mul, total_faces]

end Direct.Repetition.Optimize
