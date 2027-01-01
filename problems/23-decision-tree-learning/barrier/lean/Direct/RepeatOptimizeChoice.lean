import Direct.RepeatOptimizeData

/-!
# Comparing constants and split choices

Each table entry carries a tree together with its rational cost. The scan
starts with the better constant. A split with left budget b uses right
budget k-b, with both budgets positive. These are upper bounds on leaves,
so unused budget is harmless and the one-leaf option is always present.
-/

open UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

variable {I J A : Type}

structure Entry (I : Type) where
  tree : DT I
  cost : ℚ

def branch (i : I) (l r : Entry I) : Entry I :=
  ⟨.ask i l.tree r.tree, (l.cost + r.cost) / 2⟩

/-- Retain the default on ties. In particular a split must improve the
better constant to be chosen. -/
def select (base : Entry I) (trial : A → Entry I) : List A → Entry I
  | [] => base
  | a :: rest =>
    let old := select base trial rest
    let new := trial a
    if new.cost < old.cost then new else old

theorem select_spec (base : Entry I) (trial : A → Entry I) (xs : List A) :
    (select base trial xs = base ∨ ∃ a ∈ xs, select base trial xs = trial a) ∧
    (select base trial xs).cost ≤ base.cost ∧
    ∀ a ∈ xs, (select base trial xs).cost ≤ (trial a).cost := by
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    obtain ⟨chosen, stop, best⟩ := ih
    rw [select]
    split
    · rename_i better
      refine ⟨Or.inr ⟨a, List.mem_cons_self, rfl⟩, better.le.trans stop, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | old
      · exact le_rfl
      exact better.le.trans (best b old)
    rename_i worse
    refine ⟨?_, stop, ?_⟩
    · rcases chosen with eq | ⟨b, old, eq⟩
      · exact Or.inl eq
      exact Or.inr ⟨b, List.mem_cons_of_mem a old, eq⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | old
    · exact le_of_not_gt worse
    exact best b old

def budgets (s : ℕ) := List.range' 1 s

theorem mem_budgets {k s : ℕ} : k ∈ budgets s ↔ 1 ≤ k ∧ k ≤ s := by
  rw [budgets, List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  intro h
  exact ⟨k-1, by omega, by omega⟩

variable [Fintype J] [Fintype I] (P : Problem I J) (F : Face I)

def constant (b : Bool) : Entry I := ⟨.leaf b, price P F b⟩

def stop : Entry I := select (constant P F false) (constant P F) [true]

theorem stop_spec :
    (∃ b, stop P F = constant P F b) ∧
    ∀ b, (stop P F).cost ≤ Unate.leafScore P.words P.labels F b := by
  obtain ⟨picked, neg, pos⟩ := select_spec (constant P F false) (constant P F) [true]
  constructor
  · rcases picked with eq | ⟨b, _, eq⟩
    · exact ⟨false, eq⟩
    exact ⟨b, eq⟩
  intro b
  rw [← price_eq]
  cases b
  · exact neg
  exact pos true List.mem_cons_self

variable [DecidableEq I]

def options (k : ℕ) : List (I × ℕ) := tests P F ×ˢ budgets (k-1)

theorem mem_options {i : I} {b k : ℕ} :
    (i,b) ∈ options P F k ↔ Allowed P F i ∧ 1 ≤ b ∧ b < k := by
  rw [options, List.mem_product, mem_tests, mem_budgets]
  exact and_congr_right fun _ => by omega

/-- Compare the two indicated child entries. -/
def splitEntry (child : Face I → ℕ → Entry I) (k : ℕ) (a : I × ℕ) : Entry I :=
  branch a.1 (child (pin F a.1 false) a.2) (child (pin F a.1 true) (k-a.2))

def step (child : Face I → ℕ → Entry I) (k : ℕ) : Entry I :=
  select (stop P F) (splitEntry F child k) (options P F k)

end Direct.Repetition.Optimize
