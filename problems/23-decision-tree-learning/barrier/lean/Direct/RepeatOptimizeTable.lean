import Direct.RepeatOptimizeStep

/-!
# Tables of optimal subtrees on the reachable faces

Moving forward, the computation forms one list of distinct faces per
level. On return it fills one table per level from the table immediately
below. Every key consists of a face and a positive leaf budget. Tables
are ordinary lists of key-value pairs, with exact rational costs.
-/

open UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {I J K V : Type}

private def lookup [DecidableEq K] (fallback : V) (q : K) : List (K × V) → V
  | [] => fallback
  | (k,v) :: rest => if q = k then v else lookup fallback q rest

private theorem lookup_map [DecidableEq K] (fallback : V) (value : K → V)
    {q : K} {keys : List K} (mem : q ∈ keys) :
    lookup fallback q (keys.map fun k => (k, value k)) = value q := by
  induction keys with
  | nil => simp at mem
  | cons k keys ih =>
    rw [List.map_cons, lookup]
    by_cases eq : q = k
    · rw [if_pos eq, eq]
    rw [if_neg eq]
    exact ih ((List.mem_cons.mp mem).resolve_left eq)

abbrev Table (I : Type) := List ((Face I × ℕ) × Entry I)

def fill (X : List (Face I)) (s : ℕ) (value : Face I → ℕ → Entry I) : Table I :=
  (X ×ˢ budgets s).map fun key => (key, value key.1 key.2)

variable [Fintype I]

/-- The default makes lookup total. All queries in the proof of optimality
have a present face and a budget between one and s. -/
def readEntry (T : Table I) (F : Face I) (k : ℕ) : Entry I :=
  lookup ⟨.leaf false, 0⟩ (F,k) T

theorem read_fill (value : Face I → ℕ → Entry I) {X : List (Face I)}
    {F : Face I} {k s : ℕ} (mem : F ∈ X) (pos : 0 < k) (cap : k ≤ s) :
    readEntry (fill X s value) F k = value F k := by
  unfold readEntry fill
  exact lookup_map (K := Face I × ℕ) (V := Entry I) ⟨.leaf false, 0⟩
    (fun key => value key.1 key.2)
    (List.mem_product.mpr ⟨mem, mem_budgets.mpr ⟨pos, cap⟩⟩)

variable [DecidableEq I] [Fintype J] (P : Problem I J)

/-- Generate both answers for every admitted test, then keep one copy
of each face even when several orders of questions reach it. -/
def expand (X : List (Face I)) : List (Face I) :=
  (X.flatMap fun F =>
    (tests P F).flatMap fun i => [pin F i false, pin F i true]).dedup

theorem mem_expand {X : List (Face I)} {G : Face I} :
    G ∈ expand P X ↔ ∃ F ∈ X, ∃ i, Allowed P F i ∧ ∃ b, pin F i b = G := by
  rw [expand, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨F, mem, h⟩
    obtain ⟨i, test, hit⟩ := List.mem_flatMap.mp h
    refine ⟨F, mem, i, (mem_tests P F i).mp test, ?_⟩
    rcases List.mem_cons.mp hit with eq | eq
    · exact ⟨false, eq.symm⟩
    exact ⟨true, (List.mem_singleton.mp eq).symm⟩
  rintro ⟨F, mem, i, pass, b, rfl⟩
  refine ⟨F, mem, List.mem_flatMap.mpr ⟨i, (mem_tests P F i).mpr pass, ?_⟩⟩
  cases b <;> simp

/-- The recursive call is shared by all cells of the present level. -/
def table (s : ℕ) : ℕ → List (Face I) → Table I
  | 0, X => fill X s (fun F _ => stop P F)
  | d+1, X =>
    let below := table s d (expand P X)
    fill X s (fun F k => step P F (readEntry below) k)

theorem table_optimal (s d : ℕ) (X : List (Face I)) {F : Face I} {k : ℕ}
    (mem : F ∈ X) (pos : 0 < k) (cap : k ≤ s) :
    Optimal P F d k (readEntry (table P s d X) F k) := by
  induction d generalizing X F k with
  | zero =>
    rw [table, read_fill _ mem pos cap]
    exact optimal_zero P F pos
  | succ d ih =>
    rw [table, read_fill _ mem pos cap]
    refine optimal_step _ pos ?_
    intro i pass bit n positive small
    have child : pin F i bit ∈ expand P X :=
      (mem_expand P).mpr ⟨F, mem, i, pass, bit, rfl⟩
    exact ih _ child positive (small.le.trans cap)

def result (s : ℕ) : Entry I := readEntry (table P s P.D [blank]) blank s

theorem result_optimal {s : ℕ} (pos : 1 ≤ s) :
    Optimal P blank P.D s (result P s) :=
  table_optimal P s P.D [blank] List.mem_cons_self pos le_rfl

/-- For any input sample, the root entry is an admitted tree and its
estimated loss is minimum among all admitted trees with at most s leaves. -/
theorem result_spec {s : ℕ} (pos : 1 ≤ s) :
    Unate.Candidate (Unate.empirical P.words P.labels) s P.D P.m P.rate (result P s).tree ∧
    ∀ v, Unate.Candidate (Unate.empirical P.words P.labels) s P.D P.m P.rate v →
      Unate.score P.words P.labels blank (result P s).tree ≤
        Unate.score P.words P.labels blank v := by
  obtain ⟨valid, best⟩ := result_optimal P pos
  have ok := valid.feasible
  refine ⟨⟨ok.fresh, ok.short, ok.size, ok.supported⟩, fun v h => ?_⟩
  rw [← valid.price_eq]
  exact best v ⟨h.fresh, h.short, h.size, h.supported⟩

end Direct.Repetition.Optimize
