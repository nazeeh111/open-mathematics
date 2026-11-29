import FormulaAvoidability

namespace FormulaAvoidability

structure PrefixPresentation (α : Type) where
  stage : Nat → List α
  nested : ∀ n, stage n <+: stage (n + 1)
  grows : ∀ n, n ≤ (stage n).length

namespace PrefixPresentation

variable (presentation : PrefixPresentation α)

def limit (i : Nat) : α :=
  (presentation.stage (i + 1))[i]'(by have := presentation.grows (i + 1); omega)

private theorem prefix_le {i n : Nat} (le : i ≤ n) :
    presentation.stage i <+: presentation.stage n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases atEnd : i = n + 1
    · subst i
      exact ⟨[], by simp⟩
    · exact (ih (by omega)).trans (presentation.nested n)

private theorem prefix_get {prefixWord word : List α} (prefixProof : prefixWord <+: word)
    (i : Nat) (bound : i < prefixWord.length) :
    word[i]'(Nat.lt_of_lt_of_le bound prefixProof.length_le) = prefixWord[i] := by
  obtain ⟨rest, rfl⟩ := prefixProof
  exact List.getElem_append_left bound

theorem limit_agrees (n i : Nat) (index : i < (presentation.stage n).length) :
    presentation.limit i = (presentation.stage n)[i] := by
  unfold limit
  by_cases le : i + 1 ≤ n
  · exact (prefix_get (presentation.prefix_le le) i (by have := presentation.grows (i + 1); omega)).symm
  · exact prefix_get (presentation.prefix_le (by omega : n ≤ i + 1)) i index

theorem factor_of_stage {n : Nat} {fragment : List α}
    (contained : fragment <:+: presentation.stage n) : Factor presentation.limit fragment := by
  obtain ⟨start, bound, agrees⟩ := List.isInfix_iff.mp contained
  refine ⟨start, ?_⟩
  intro i
  have index : i.val + start < (presentation.stage n).length := by have := i.isLt; omega
  have matched := agrees i.val i.isLt
  rw [List.getElem?_eq_getElem index, Option.some.injEq] at matched
  simpa [Nat.add_comm, List.get_eq_getElem] using
    (presentation.limit_agrees n (i.val + start) index).trans matched

theorem factor_in_stage {start : Nat} {fragment : List α}
    (agrees : ∀ i : Fin fragment.length, presentation.limit (start + i.val) = fragment.get i)
    {n : Nat} (bound : start + fragment.length ≤ n) :
    fragment <:+: presentation.stage n := by
  have stageLength := presentation.grows n
  refine List.isInfix_iff.mpr ⟨start, by omega, ?_⟩
  intro i hi
  have index : i + start < (presentation.stage n).length := by omega
  rw [List.getElem?_eq_getElem index, Option.some.injEq]
  apply (presentation.limit_agrees n (i + start) index).symm.trans
  simpa [Nat.add_comm, List.get_eq_getElem] using agrees ⟨i, hi⟩

def FiniteOccurs (word : List α) : Prop :=
  ∃ a b c d : List α, a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
    (a ++ b ++ c ++ d ++ a ++ d ++ c) <:+: word ∧
    (c ++ d ++ a ++ d ++ c ++ b ++ a) <:+: word

/-- Both fragments of a shared occurrence in the limit appear together in a
single stage of its growing prefix presentation. -/
theorem occurs_limit_iff_stage :
    Occurs presentation.limit ↔ ∃ n, FiniteOccurs (presentation.stage n) := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, ⟨i, first⟩, ⟨j, second⟩⟩
    let left := a ++ b ++ c ++ d ++ a ++ d ++ c
    let right := c ++ d ++ a ++ d ++ c ++ b ++ a
    let n := max (i + left.length) (j + right.length)
    exact ⟨n, a, b, c, d, ha, hb, hc, hd,
      presentation.factor_in_stage first (Nat.le_max_left _ _),
      presentation.factor_in_stage second (Nat.le_max_right _ _)⟩
  · rintro ⟨n, a, b, c, d, ha, hb, hc, hd, first, second⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd,
      presentation.factor_of_stage first, presentation.factor_of_stage second⟩

end PrefixPresentation

namespace B5

def source (x : Fin 5) : List (Fin 5) :=
  if x = 0 then [0, 1] else if x = 1 then [2, 3] else if x = 2 then [4]
  else if x = 3 then [2, 1] else [0]

def codingOne (x : Fin 5) : List (Fin 2) :=
  if x = 0 then [0, 0, 0, 0] else if x = 1 then [1, 0, 1, 1]
  else if x = 2 then [0, 0, 1, 1] else if x = 3 then [1, 1, 0, 1] else [1, 0]

def codingTwo (x : Fin 5) : List (Fin 2) :=
  if x = 0 then [0, 0, 0, 0] else if x = 1 then [1, 1, 0, 1]
  else if x = 2 then [1, 1, 0, 0] else if x = 3 then [0, 1] else [1, 0, 1, 1]

def apply (morphism : α → List β) (word : List α) : List β := word.flatMap morphism

theorem apply_append (morphism : α → List β) (left right : List α) :
    apply morphism (left ++ right) = apply morphism left ++ apply morphism right := by
  simp [apply]

theorem length_le_apply {morphism : α → List β} (nonerasing : ∀ x, morphism x ≠ [])
    (word : List α) : word.length ≤ (apply morphism word).length := by
  induction word with
  | nil => simp [apply]
  | cons letter tail ih =>
    have pos : 0 < (morphism letter).length := by
      cases e : morphism letter with
      | nil => exact (nonerasing letter e).elim
      | cons => simp
    simp only [apply, List.flatMap_cons, List.length_cons, List.length_append] at *
    omega

private def tailIterate : Nat → List (Fin 5)
  | 0 => [1]
  | n + 1 => apply source (tailIterate n)

def iterate : Nat → List (Fin 5)
  | 0 => [0]
  | n + 1 => iterate n ++ tailIterate n

theorem iterate_step (n : Nat) : apply source (iterate n) = iterate (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [iterate, apply_append, ih, tailIterate]

private theorem source_nonerasing : ∀ x, source x ≠ [] := by decide

private theorem tail_grows (n : Nat) : 1 ≤ (tailIterate n).length := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.le_trans ih (length_le_apply source_nonerasing _)

private theorem iterate_grows (n : Nat) : n ≤ (iterate n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have tail := tail_grows n
    simp only [iterate, List.length_append]
    omega

def presentation : PrefixPresentation (Fin 5) where
  stage := iterate
  nested := fun n => List.prefix_append (iterate n) (tailIterate n)
  grows := iterate_grows

def codedPresentation (coding : Fin 5 → List (Fin 2)) (nonerasing : ∀ x, coding x ≠ []) :
    PrefixPresentation (Fin 2) where
  stage := fun n => apply coding (iterate n)
  nested := fun n => by
    simp only [iterate, apply_append]
    exact List.prefix_append _ _
  grows := fun n => Nat.le_trans (iterate_grows n) (length_le_apply nonerasing _)

def firstCandidate : PrefixPresentation (Fin 2) := codedPresentation codingOne (by decide)
def secondCandidate : PrefixPresentation (Fin 2) := codedPresentation codingTwo (by decide)

example : iterate 3 = [0, 1, 2, 3, 4, 2, 1] := by decide

end B5

/-- A sound closed descent procedure must produce a concrete smaller witness
from every realizable state. This theorem checks the well-founded argument.
Soundness of the individual transitions is an independent input. -/
theorem no_ranked_realizations {State : Type} (allowed : State → Prop)
    (realizes : State → Nat → Prop)
    (descent : ∀ state rank, allowed state → realizes state rank →
      ∃ next rate, allowed next ∧ realizes next rate ∧ rate < rank) :
    ∀ state rank, allowed state → ¬ realizes state rank := by
  intro state rank
  induction rank using Nat.strongRecOn generalizing state with
  | ind rank ih =>
    intro valid witness
    obtain ⟨next, smaller, nextValid, nextWitness, less⟩ := descent state rank valid witness
    exact ih smaller less next nextValid nextWitness

#print axioms PrefixPresentation.occurs_limit_iff_stage
#print axioms B5.iterate_step
#print axioms no_ranked_realizations

end FormulaAvoidability
