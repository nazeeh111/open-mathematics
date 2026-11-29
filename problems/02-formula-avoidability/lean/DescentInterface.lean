import MorphicLimit

namespace FormulaAvoidability.B5.Descent

abbrev Variable := Fin 4
abbrev Pattern (α : Type) := List (Variable ⊕ α)
abbrev State := List (Pattern (Fin 2)) ⊕ List (Pattern (Fin 5))

def instantiate (assignment : Variable → List α) (pattern : Pattern α) : List α :=
  pattern.flatMap fun token => token.elim assignment fun letter => [letter]

def Realizes (word : InfiniteWord α) (patterns : List (Pattern α))
    (assignment : Variable → List α) : Prop :=
  ∀ pattern ∈ patterns, (∀ v, .inl v ∈ pattern → assignment v ≠ []) ∧
    Factor word (instantiate assignment pattern)

private def active (patterns : List (Pattern α)) (v : Variable) : Bool :=
  patterns.any (fun pattern => pattern.any (fun token => token.elim (· == v) (fun _ => false)))

private def weight (patterns : List (Pattern α)) (assignment : Variable → List α)
    (v : Variable) : Nat :=
  if active patterns v then (assignment v).length else 0

def rank (patterns : List (Pattern α)) (assignment : Variable → List α) : Nat :=
  weight patterns assignment 0 + weight patterns assignment 1 +
    weight patterns assignment 2 + weight patterns assignment 3

private def ranked (word : InfiniteWord α) (patterns : List (Pattern α)) (measure : Nat) : Prop :=
  ∃ assignment, Realizes word patterns assignment ∧ rank patterns assignment = measure

def rankedRealizes (candidate : PrefixPresentation (Fin 2)) (state : State) (measure : Nat) : Prop :=
  match state with
  | .inl patterns => ranked candidate.limit patterns measure
  | .inr patterns => ranked B5.presentation.limit patterns measure

def formula (α : Type) : List (Pattern α) :=
  [[0, 1, 2, 3, 0, 3, 2].map Sum.inl, [2, 3, 0, 3, 2, 1, 0].map Sum.inl]

theorem occurs_iff_realizes_formula (word : InfiniteWord α) :
    Occurs word ↔ ∃ assignment, Realizes word (formula α) assignment := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, first, second⟩
    let assignment (v : Variable) := if v = 0 then a else if v = 1 then b else if v = 2 then c else d
    have nonempty (v : Variable) : assignment v ≠ [] := by
      by_cases zero : v = 0
      · simpa [assignment, zero] using ha
      by_cases one : v = 1
      · simpa [assignment, zero, one] using hb
      by_cases two : v = 2
      · simpa [assignment, zero, one, two] using hc
      · simpa [assignment, zero, one, two] using hd
    refine ⟨assignment, ?_⟩
    intro pattern member
    refine ⟨fun v _ => nonempty v, ?_⟩
    simp only [formula, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simpa [instantiate, assignment, List.append_assoc] using first
    · simpa [instantiate, assignment, List.append_assoc] using second
  · rintro ⟨assignment, realizes⟩
    have first := realizes _ (by simp [formula] : [0, 1, 2, 3, 0, 3, 2].map Sum.inl ∈ formula α)
    have second := realizes _ (by simp [formula] : [2, 3, 0, 3, 2, 1, 0].map Sum.inl ∈ formula α)
    refine ⟨assignment 0, assignment 1, assignment 2, assignment 3,
      first.1 0 (by simp), first.1 1 (by simp), first.1 2 (by simp), first.1 3 (by simp), ?_, ?_⟩
    · simpa [instantiate, List.append_assoc] using first.2
    · simpa [instantiate, List.append_assoc] using second.2

private def freezeToken (v : Variable) (replacement : List α) (token : Variable ⊕ α) :
    Pattern α :=
  match token with
  | .inl w => if w = v then replacement.map Sum.inr else [.inl w]
  | .inr letter => [.inr letter]

def freeze (v : Variable) (replacement : List α) (patterns : List (Pattern α)) :
    List (Pattern α) :=
  patterns.map (fun pattern => pattern.flatMap (freezeToken v replacement))

private theorem instantiate_constants (assignment : Variable → List α) (letters : List α) :
    instantiate assignment (letters.map Sum.inr) = letters := by
  induction letters with
  | nil => rfl
  | cons letter rest ih =>
    simpa only [List.map_cons, instantiate, List.flatMap_cons, Sum.elim_inr,
      List.singleton_append] using congrArg (List.cons letter) ih

private theorem instantiate_frozen (assignment : Variable → List α) (v : Variable)
    (pattern : Pattern α) :
    instantiate assignment (pattern.flatMap (freezeToken v (assignment v))) =
      instantiate assignment pattern := by
  induction pattern with
  | nil => rfl
  | cons token rest ih =>
    simp only [List.flatMap_cons, instantiate, List.flatMap_append] at ih ⊢
    rw [ih]
    cases token with
    | inr => rfl
    | inl w =>
      by_cases eq : w = v
      · subst w
        simp only [freezeToken, if_pos rfl, if_true, Sum.elim_inl]
        rw [← instantiate, instantiate_constants]
      · simp [freezeToken, eq]

private theorem live_of_frozen {pattern : Pattern α} {replacement : List α} {v w : Variable}
    (live : .inl w ∈ pattern.flatMap (freezeToken v replacement)) :
    .inl w ∈ pattern ∧ w ≠ v := by
  obtain ⟨token, inPattern, fromToken⟩ := List.mem_flatMap.mp live
  cases token with
  | inr =>
    simp [freezeToken] at fromToken
  | inl x =>
    by_cases eq : x = v
    · simp [freezeToken, eq] at fromToken
    · simp only [freezeToken, if_neg eq, List.mem_singleton, Sum.inl.injEq] at fromToken
      subst x
      exact ⟨inPattern, eq⟩

/-- Replacing a live variable by its realized image preserves every fragment
and leaves the shared assignment valid on all remaining variables. -/
theorem freeze_realizes {word : InfiniteWord α} {patterns : List (Pattern α)}
    {assignment : Variable → List α} (realizes : Realizes word patterns assignment)
    (v : Variable) : Realizes word (freeze v (assignment v) patterns) assignment := by
  intro pattern member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨nonerasing, contains⟩ := realizes original originalMember
  exact ⟨fun w active => nonerasing w (live_of_frozen active).1,
    by simpa only [instantiate_frozen] using contains⟩

/-- The variable replaced by a literal image is absent from the resulting state. -/
theorem freeze_removes {patterns : List (Pattern α)} {replacement : List α} {v : Variable}
    {pattern : Pattern α} (member : pattern ∈ freeze v replacement patterns) : .inl v ∉ pattern := by
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  exact fun active => (live_of_frozen active).2 rfl

private theorem active_iff {patterns : List (Pattern α)} {v : Variable} :
    active patterns v = true ↔ ∃ pattern ∈ patterns, .inl v ∈ pattern := by
  simp only [active, List.any_eq_true]
  constructor
  · rintro ⟨pattern, member, token, tokenMember, test⟩
    cases token with
    | inl x =>
      have eq : x = v := by simpa using test
      exact ⟨pattern, member, eq ▸ tokenMember⟩
    | inr letter => simp at test
  · rintro ⟨pattern, member, live⟩
    exact ⟨pattern, member, .inl v, live, by simp⟩

/-- Freezing a live variable strictly decreases total live image length. -/
theorem freeze_decreases {word : InfiniteWord α} {patterns : List (Pattern α)}
    {assignment : Variable → List α} (realizes : Realizes word patterns assignment)
    {v : Variable} (live : ∃ pattern ∈ patterns, .inl v ∈ pattern) :
    rank (freeze v (assignment v) patterns) assignment < rank patterns assignment := by
  let frozen := freeze v (assignment v) patterns
  have bounded (w : Variable) : weight frozen assignment w ≤ weight patterns assignment w := by
    by_cases liveFrozen : active frozen w = true
    · obtain ⟨pattern, member, token⟩ := active_iff.mp liveFrozen
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      have originalLive := active_iff.mpr ⟨original, originalMember, (live_of_frozen token).1⟩
      simp [weight, liveFrozen, originalLive]
    · simp [weight, liveFrozen]
  have strict : weight frozen assignment v < weight patterns assignment v := by
    have removed : ¬ active frozen v = true := by
      intro test
      obtain ⟨pattern, member, variableMember⟩ := active_iff.mp test
      exact freeze_removes member variableMember
    obtain ⟨pattern, member, token⟩ := live
    have nonempty := (realizes pattern member).1 v token
    have positive : 0 < (assignment v).length := by
      cases eq : assignment v with
      | nil => exact (nonempty eq).elim
      | cons => simp
    simpa [weight, removed, active_iff.mpr ⟨pattern, member, token⟩] using positive
  have h0 := bounded 0
  have h1 := bounded 1
  have h2 := bounded 2
  have h3 := bounded 3
  unfold rank
  change weight frozen assignment 0 + weight frozen assignment 1 +
    weight frozen assignment 2 + weight frozen assignment 3 < _
  have all : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by decide
  rcases all v with eq | eq | eq | eq <;> rw [eq] at strict <;> omega

/-- A nonempty trim and nonerasing decoding strictly shorten a variable
image. The hypotheses can be discharged using local synchronization. -/
theorem shorter_of_nonempty_trim {morphism : α → List β} (nonerasing : ∀ x, morphism x ≠ [])
    {original left right : List β} {decoded : List α}
    (trimmed : original = left ++ B5.apply morphism decoded ++ right)
    (proper : left ≠ [] ∨ right ≠ []) : decoded.length < original.length := by
  have lower := B5.length_le_apply nonerasing decoded
  have positive : 0 < left.length + right.length := by
    cases left <;> cases right <;> simp_all <;> omega
  simp only [trimmed, List.length_append]
  omega

/-- A state table proves avoidance if it contains the starting formula and
every realization of an allowed state induces a smaller realization of an
allowed state. The semantic transition implication is a separate hypothesis. -/
theorem avoids_of_closed_descent (candidate : PrefixPresentation (Fin 2)) (allowed : State → Prop)
    (initial : allowed (.inl (formula (Fin 2))))
    (sound : ∀ state measure, allowed state → rankedRealizes candidate state measure →
      ∃ next smaller, allowed next ∧ rankedRealizes candidate next smaller ∧ smaller < measure) :
    Avoids candidate.limit := by
  intro occurs
  obtain ⟨assignment, realizes⟩ := (occurs_iff_realizes_formula candidate.limit).mp occurs
  exact no_ranked_realizations allowed (rankedRealizes candidate) sound
    (.inl (formula (Fin 2))) (rank (formula (Fin 2)) assignment) initial
    ⟨assignment, realizes, rfl⟩

#print axioms occurs_iff_realizes_formula
#print axioms freeze_realizes
#print axioms freeze_removes
#print axioms freeze_decreases
#print axioms shorter_of_nonempty_trim
#print axioms avoids_of_closed_descent

end FormulaAvoidability.B5.Descent
