import Direct.RepeatOptimizeLevels
import Direct.FitOptStep

/-!
# A single fit by dynamic programming on reached faces

The forward scan expands each face by both answers to every admitted
question, merging equal faces. On return, each table shares one child
table across all its entries. The table proof supplies a present key
for every lookup used in the minimization.
-/

open Finset
namespace Direct.Fit.Opt
open Repetition Repetition.Cut
open Repetition.Optimize (Table readEntry read_fill budgets)

variable {I : Type} [Fintype I] [LinearOrder I] (ok : Face I → I → Bool)

def expand (X : List (Face I)) : List (Face I) :=
  (X.flatMap fun F =>
    (tests ok F).flatMap fun i => [pin F i false, pin F i true]).dedup

theorem mem_expand {X : List (Face I)} {G : Face I} :
    G ∈ expand ok X ↔ ∃ F ∈ X, ∃ i, Allowed ok F i ∧ ∃ b, pin F i b = G := by
  rw [expand, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨F, mem, h⟩
    obtain ⟨i, test, hit⟩ := List.mem_flatMap.mp h
    refine ⟨F, mem, i, (mem_tests ok).mp test, ?_⟩
    rcases List.mem_cons.mp hit with eq | eq
    · exact ⟨false, eq.symm⟩
    exact ⟨true, (List.mem_singleton.mp eq).symm⟩
  rintro ⟨F, mem, i, pass, b, rfl⟩
  refine ⟨F, mem, List.mem_flatMap.mpr ⟨i, (mem_tests ok).mpr pass, ?_⟩⟩
  cases b <;> simp

/-- The lists passed to successive recursive calls from the root. -/
def frontier : ℕ → List (Face I)
  | 0 => [blank]
  | n+1 => expand ok (frontier n)

theorem frontier_nodup (n : ℕ) : (frontier ok n).Nodup := by
  cases n with
  | zero => simp [frontier]
  | succ n =>
    rw [frontier, expand]
    exact List.nodup_dedup _

theorem frontier_subset {F : Face I} {n : ℕ} (mem : F ∈ frontier ok n) :
    F ∈ Ledger.dictionary (Allowed ok) ∧ Prune.width F = n := by
  induction n generalizing F with
  | zero =>
    rw [frontier, List.mem_singleton] at mem
    subst F
    exact ⟨Ledger.root_mem _, Prune.width_blank⟩
  | succ n ih =>
    rw [frontier, mem_expand] at mem
    obtain ⟨G, old, i, pass, b, rfl⟩ := mem
    obtain ⟨here, size⟩ := ih old
    exact ⟨Ledger.child_mem here pass b, by rw [Prune.width_pin pass.1, size]⟩

theorem reached_frontier {F : Face I} (arr : Ledger.Reachable (Allowed ok) F) :
    F ∈ frontier ok (Prune.width F) := by
  induction arr with
  | root => simp [Prune.width_blank, frontier]
  | @step G i b _ pass ih =>
    rw [Prune.width_pin pass.1, frontier, mem_expand]
    exact ⟨G, ih, i, pass, b, rfl⟩

theorem frontier_eq (n : ℕ) :
    (frontier ok n).toFinset =
      (Ledger.dictionary (Allowed ok)).filter (fun F => Prune.width F = n) := by
  ext F
  rw [List.mem_toFinset, mem_filter]
  refine ⟨frontier_subset ok, ?_⟩
  rintro ⟨mem, rfl⟩
  exact reached_frontier ok (Ledger.mem_dictionary.mp mem)

variable (fee : Face I → Bool → ℚ)

/-- A row is keyed by its face and remaining leaf budget. Only the next
level of completed entries is needed to compute the current level. -/
def table (s : ℕ) : ℕ → List (Face I) → Table I
  | 0, X => Optimize.fill X s (fun F _ => stop fee F)
  | d+1, X =>
    let below := table s d (expand ok X)
    Optimize.fill X s (fun F k => step ok fee F (readEntry below) k)

theorem table_optimal (s d : ℕ) (X : List (Face I)) {F : Face I} {k : ℕ}
    (mem : F ∈ X) (pos : 0 < k) (cap : k ≤ s) :
    Optimal ok fee F d k (readEntry (table ok fee s d X) F k) := by
  induction d generalizing X F k with
  | zero =>
    rw [table, read_fill _ mem pos cap]
    exact optimal_zero pos
  | succ d ih =>
    rw [table, read_fill _ mem pos cap]
    refine optimal_step _ pos ?_
    intro i pass bit n positive small
    have child : pin F i bit ∈ expand ok X :=
      (mem_expand ok).mpr ⟨F, mem, i, pass, bit, rfl⟩
    exact ih _ child positive (small.le.trans cap)

def solve (d s : ℕ) : DT I :=
  (readEntry (table ok fee s d [blank]) blank s).tree

/-- The returned tree is feasible and minimizes the given score among
all feasible trees, including those using fewer than s leaves. -/
theorem solve_spec (d : ℕ) {s : ℕ} (pos : 1 ≤ s) :
    let o := solve ok fee d s
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    Prune.Supported (fun F i => ok F i = true) blank o ∧
    ∀ t : DT I, Fresh t blank → depth t ≤ d → t.leaves ≤ s →
      Prune.Supported (fun F i => ok F i = true) blank t →
      score fee blank o ≤ score fee blank t := by
  obtain ⟨valid, best⟩ := table_optimal ok fee s d [blank] List.mem_cons_self pos le_rfl
  obtain ⟨fr, short, size, support⟩ := valid.feasible
  refine ⟨fr, short, size, support, fun t ht hd hs ha => ?_⟩
  exact valid.price_eq.ge.trans (best t ⟨ht, hd, hs, ha⟩)

theorem level_step (s : ℕ) {n d : ℕ} (short : n < d) :
    table ok fee s (d-n) (frontier ok n) =
      Optimize.fill (frontier ok n) s (fun F k =>
        step ok fee F (readEntry (table ok fee s (d-(n+1)) (frontier ok (n+1)))) k) := by
  rw [show d-n = d-(n+1)+1 by omega, table, frontier]

theorem table_length (s d : ℕ) (X : List (Face I)) :
    (table ok fee s d X).length = X.length * s := by
  cases d <;> simp only [table, Optimize.fill, List.length_map, List.length_product,
    budgets, List.length_range']

/-- The sum counts stored entries. A rule may admit questions beyond
the depth limit, so the count includes only faces up to that width. -/
theorem cell_count (s d : ℕ) :
    (∑ n ∈ range (d+1), (table ok fee s (d-n) (frontier ok n)).length) =
      ((Ledger.dictionary (Allowed ok)).filter (fun F => Prune.width F ≤ d)).card * s := by
  have count := sum_card_fiberwise_eq_card_filter
    (Ledger.dictionary (Allowed ok)) (range (d+1)) Prune.width
  simp only [mem_range, Nat.lt_succ_iff] at count
  simp only [table_length, ← sum_mul]
  refine congrArg (· * s) ((sum_congr rfl fun n _ => ?_).trans count)
  rw [← List.toFinset_card_of_nodup (frontier_nodup ok n), frontier_eq]

/-- Any finite cover of the admitted faces up to the depth limit suffices
for an upper bound. The algorithm itself never constructs this cover. -/
theorem cell_count_le (s d : ℕ) (U : Finset (Face I))
    (cover : ∀ F, Ledger.Reachable (Allowed ok) F → Prune.width F ≤ d → F ∈ U) :
    (∑ n ∈ range (d+1), (table ok fee s (d-n) (frontier ok n)).length) ≤ U.card * s := by
  rw [cell_count]
  refine Nat.mul_le_mul_right s (card_le_card ?_)
  intro F mem
  obtain ⟨reached, width⟩ := mem_filter.mp mem
  exact cover F (Ledger.mem_dictionary.mp reached) width

end Direct.Fit.Opt
