import FormulaAvoidability

open FormulaAvoidability

example {α : Type} (word : Nat → α) :
    Occurs word ↔
      ∃ a b m : List α, a ≠ [] ∧ b ≠ [] ∧
        (∃ c d : List α, c ≠ [] ∧ d ≠ [] ∧ m = c ++ d ++ a ++ d ++ c) ∧
        Factor word (a ++ b ++ m) ∧ Factor word (m ++ b ++ a) :=
  occurs_iff_shared_middle word

example {α : Type} {word : Nat → α} (avoiding : Avoids word)
    (r s : List α) (hr : r ≠ []) (hs : s ≠ []) :
    ¬ Factor word ((r ++ s) ++ (r ++ s) ++ (r ++ s) ++ r) :=
  fun factor => avoiding (occurs_of_split_cube hr hs factor)

example {α : Type} {word : Nat → α} (avoiding : Avoids word)
    (p : Nat) (hp : 2 ≤ p) (first : α) (rest : List α) (length : rest.length + 1 = p) :
    ¬ Factor word ((first :: rest) ++ (first :: rest) ++ (first :: rest) ++ [first]) :=
  fun factor => avoiding (occurs_of_three_plus_period hp first rest length factor)

example {α : Type} {word : Nat → α} (avoiding : Avoids word) :
    ¬ EventuallyPeriodic word :=
  fun periodic => avoiding (occurs_of_eventuallyPeriodic periodic)

example : BinaryAvoidable ↔
    ∀ n, ∃ prefixWord : Fin n → Fin 2, AvoidsUpTo (extendFinite prefixWord) n :=
  binaryAvoidable_iff_finiteWords

private def alternating : InfiniteWord (Fin 2) := fun i => ⟨i % 2, Nat.mod_lt _ (by decide)⟩

example : Occurs alternating := by
  apply occurs_of_three_plus_period (p := 2) (by decide) 0 [1] (by decide)
  refine ⟨0, ?_⟩
  decide

example : narayanaIterate 8 =
    [0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2] :=
  by decide

example {word : InfiniteWord (Fin 3)} (contains : Factor word (narayanaIterate 8)) :
    Occurs word :=
  occurs_of_narayanaIterate contains
