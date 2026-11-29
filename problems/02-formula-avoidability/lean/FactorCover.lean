import MorphicLimit

namespace FormulaAvoidability.B5

private theorem factor_before_append {fragment left right : List α} (offset : Nat)
    (fits : fragment.length + offset ≤ left.length)
    (matchesHere : ∀ i (h : i < fragment.length), (left ++ right)[i + offset]? = some fragment[i]) :
    fragment <:+: left := by
  refine List.isInfix_iff.mpr ⟨offset, fits, ?_⟩
  intro i hi
  simpa only [List.getElem?_append_left (by omega : i + offset < left.length)] using matchesHere i hi

private theorem factor_after_append {fragment left right : List α} (offset : Nat)
    (starts : left.length ≤ offset) (fits : fragment.length + offset ≤ (left ++ right).length)
    (matchesHere : ∀ i (h : i < fragment.length), (left ++ right)[i + offset]? = some fragment[i]) :
    fragment <:+: right := by
  simp only [List.length_append] at fits
  refine List.isInfix_iff.mpr ⟨offset - left.length, by omega, ?_⟩
  intro i hi
  have index : i + offset - left.length = i + (offset - left.length) := by omega
  simpa only [List.getElem?_append_right (by omega : left.length ≤ i + offset), index]
    using matchesHere i hi

/-- A factor of the image of a nonerasing morphism meets at most as many
source letter blocks as it has letters. -/
theorem factor_cover_at_most {morphism : α → List β} (nonerasing : ∀ x, morphism x ≠ [])
    {fragment : List β} {word : List α} (contained : fragment <:+: apply morphism word) :
    ∃ cover : List α, cover <:+: word ∧ cover.length ≤ fragment.length ∧
      fragment <:+: apply morphism cover := by
  by_cases empty : fragment = []
  · subst fragment
    exact ⟨[], ⟨[], word, rfl⟩, Nat.le_refl 0, ⟨[], [], rfl⟩⟩
  have positive : 0 < fragment.length := by
    cases fragment with
    | nil => exact (empty rfl).elim
    | cons => simp
  generalize sizeEq : word.length = size
  induction size using Nat.strongRecOn generalizing word with
  | ind size ih =>
    by_cases short : word.length ≤ fragment.length
    · exact ⟨word, ⟨[], [], by simp⟩, short, contained⟩
    cases word with
    | nil => simp at short
    | cons first tail =>
      have decomposed : apply morphism (first :: tail) = morphism first ++ apply morphism tail := rfl
      rw [decomposed] at contained
      obtain ⟨offset, fits, letters⟩ := List.isInfix_iff.mp contained
      by_cases after : (morphism first).length ≤ offset
      · obtain ⟨cover, embedded, coverLength, imageContains⟩ := ih tail.length
          (by simp at sizeEq; omega) (factor_after_append offset after fits letters) rfl
        exact ⟨cover, embedded.trans (List.suffix_append [first] tail).isInfix, coverLength, imageContains⟩
      · let beforeLast := tail.take (tail.length - 1)
        let last := tail.drop (tail.length - 1)
        have splitTail : tail = beforeLast ++ last := (List.take_append_drop _ _).symm
        have beforeLength : beforeLast.length = tail.length - 1 := by
          simp [beforeLast, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
        have imageLong := length_le_apply nonerasing beforeLast
        have coverLength : fragment.length + offset ≤
            (morphism first ++ apply morphism beforeLast).length := by
          simp only [List.length_cons] at short
          simp only [List.length_append]
          omega
        have letters' : ∀ i (h : i < fragment.length),
            ((morphism first ++ apply morphism beforeLast) ++ apply morphism last)[i + offset]? =
              some fragment[i] := by
          intro i hi
          simpa only [List.append_assoc, ← apply_append, ← splitTail] using letters i hi
        have sourceContained : fragment <:+: apply morphism (first :: beforeLast) :=
          factor_before_append offset coverLength letters'
        obtain ⟨cover, embedded, shorter, imageContains⟩ := ih (first :: beforeLast).length
          (by simp only [List.length_cons] at sizeEq short ⊢; omega) sourceContained rfl
        have sourcePrefix : first :: beforeLast <+: first :: tail :=
          ⟨last, by change first :: (beforeLast ++ last) = first :: tail; rw [← splitTail]⟩
        exact ⟨cover, embedded.trans sourcePrefix.isInfix, shorter, imageContains⟩

private theorem infix_apply (morphism : α → List β) {small large : List α}
    (contained : small <:+: large) : apply morphism small <:+: apply morphism large := by
  obtain ⟨left, right, rfl⟩ := contained
  exact ⟨apply morphism left, apply morphism right, by simp only [apply_append]⟩

/-- A cover of length at most `n` extends to one of length exactly `n`
when the whole source word has at least that length. -/
theorem factor_cover_exact {morphism : α → List β} (nonerasing : ∀ x, morphism x ≠ [])
    {fragment : List β} {word : List α} {n : Nat}
    (contained : fragment <:+: apply morphism word)
    (fragmentLength : fragment.length ≤ n) (wordLength : n ≤ word.length) :
    ∃ cover : List α, cover <:+: word ∧ cover.length = n ∧ fragment <:+: apply morphism cover := by
  obtain ⟨middle, embedded, middleLength, imageContains⟩ := factor_cover_at_most nonerasing contained
  obtain ⟨left, right, rfl⟩ := embedded
  let leftStart := left.length - (n - middle.length)
  let leftPart := left.drop leftStart
  let rightSize := n - (leftPart.length + middle.length)
  let rightPart := right.take rightSize
  let cover := leftPart ++ middle ++ rightPart
  have coverLength : cover.length = n := by
    simp only [cover, rightPart, rightSize, leftPart, leftStart, List.length_append,
      List.length_drop, List.length_take]
    simp only [List.length_append] at wordLength
    omega
  have covered : cover <:+: left ++ middle ++ right := by
    refine ⟨left.take leftStart, right.drop rightSize, ?_⟩
    simp only [cover, leftPart, rightPart, List.append_assoc]
    rw [List.take_append_drop]
    simp only [← List.append_assoc]
    rw [List.take_append_drop]
  have internal : middle <:+: cover :=
    ⟨leftPart, rightPart, rfl⟩
  exact ⟨cover, covered, coverLength, imageContains.trans (infix_apply _ internal)⟩

/-- Any language of length-`n` factors that contains the initial iterate
factors and is closed under length-`n) factors of images contains the
entire length-`n` language of the B5 source limit. -/
theorem source_factor_closed {n initial : Nat} (initialSize : n ≤ (iterate initial).length)
    (known : List (Fin 5) → Prop)
    (seed : ∀ fragment, fragment.length = n → fragment <:+: iterate initial → known fragment)
    (closed : ∀ block fragment, known block → fragment.length = n →
      fragment <:+: apply source block → known fragment) :
    ∀ fragment, fragment.length = n → Factor presentation.limit fragment → known fragment := by
  have growth (k : Nat) : n ≤ (iterate (initial + k)).length := by
    induction k with
    | zero => exact initialSize
    | succ k ih =>
      have nested := (presentation.nested (initial + k)).length_le
      exact Nat.le_trans ih nested
  have inductionProof (k : Nat) :
      ∀ fragment, fragment.length = n → fragment <:+: iterate (initial + k) → known fragment := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      intro fragment length contained
      rw [show initial + (k + 1) = (initial + k) + 1 by omega, ← iterate_step] at contained
      obtain ⟨cover, containsCover, coverLength, imageContains⟩ :=
        factor_cover_exact (morphism := source) (by decide) contained (by omega) (growth k)
      exact closed cover fragment (ih cover coverLength containsCover) length imageContains
  rintro fragment length ⟨start, agrees⟩
  exact inductionProof (start + n) fragment length
    (presentation.factor_in_stage agrees (by omega))

/-- A length-`n` factor of a nonerasing coding of B5 is contained in the
image of a length-`n` factor of the B5 source. -/
theorem coded_factor_cover (coding : Fin 5 → List (Fin 2))
    (nonerasing : ∀ x, coding x ≠ []) {fragment : List (Fin 2)}
    (contained : Factor (codedPresentation coding nonerasing).limit fragment) :
    ∃ cover : List (Fin 5), cover.length = fragment.length ∧
      Factor presentation.limit cover ∧ fragment <:+: apply coding cover := by
  obtain ⟨start, agrees⟩ := contained
  let stage := start + fragment.length
  have stageFactor := (codedPresentation coding nonerasing).factor_in_stage agrees
    (n := stage) (Nat.le_refl _)
  have enoughSource : fragment.length ≤ (iterate stage).length :=
    Nat.le_trans (Nat.le_add_left _ _) (presentation.grows stage)
  obtain ⟨cover, sourceFactor, coverLength, imageFactor⟩ :=
    factor_cover_exact nonerasing stageFactor (Nat.le_refl _) enoughSource
  exact ⟨cover, coverLength, presentation.factor_of_stage sourceFactor, imageFactor⟩

#print axioms factor_cover_exact
#print axioms source_factor_closed
#print axioms coded_factor_cover

end FormulaAvoidability.B5
