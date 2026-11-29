import DescentInterface
import FactorCover

open FormulaAvoidability

example : B5.iterate 2 = [0, 1, 2, 3] := by decide

example : B5.firstCandidate.stage 1 = [0, 0, 0, 0, 1, 0, 1, 1] := by decide

example : B5.secondCandidate.stage 1 = [0, 0, 0, 0, 1, 1, 0, 1] := by decide

example :
    Occurs B5.firstCandidate.limit ↔
      ∃ n, PrefixPresentation.FiniteOccurs (B5.apply B5.codingOne (B5.iterate n)) :=
  B5.firstCandidate.occurs_limit_iff_stage

example :
    Occurs B5.secondCandidate.limit ↔
      ∃ n, PrefixPresentation.FiniteOccurs (B5.apply B5.codingTwo (B5.iterate n)) :=
  B5.secondCandidate.occurs_limit_iff_stage

example {fragment : List (Fin 2)} (contained : Factor B5.firstCandidate.limit fragment) :
    ∃ cover : List (Fin 5), cover.length = fragment.length ∧
      Factor B5.presentation.limit cover ∧ fragment <:+: B5.apply B5.codingOne cover :=
  B5.coded_factor_cover B5.codingOne (by decide) contained

example {word : InfiniteWord Bool} {patterns : List (B5.Descent.Pattern Bool)}
    {assignment : B5.Descent.Variable → List Bool}
    (realizes : B5.Descent.Realizes word patterns assignment)
    {v : B5.Descent.Variable} (live : ∃ pattern ∈ patterns, .inl v ∈ pattern) :
    B5.Descent.Realizes word (B5.Descent.freeze v (assignment v) patterns) assignment ∧
      B5.Descent.rank (B5.Descent.freeze v (assignment v) patterns) assignment <
        B5.Descent.rank patterns assignment :=
  ⟨B5.Descent.freeze_realizes realizes v, B5.Descent.freeze_decreases realizes live⟩
