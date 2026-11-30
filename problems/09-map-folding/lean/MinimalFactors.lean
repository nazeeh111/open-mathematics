import Std

/-! Minimal bad prefixes and seed recovery in a prefix-closed language. -/

namespace MapFolding.MinimalFactors

def PrefixClosed (good : List α → Prop) : Prop :=
  ∀ ⦃pre word⦄, pre <+: word → good word → good pre

private theorem least_failure (p : Nat → Prop) (bound : Nat)
    (failure : ∃ n, n ≤ bound ∧ ¬ p n) :
    ∃ n, n ≤ bound ∧ ¬ p n ∧ ∀ k, k < n → p k := by
  induction bound with
  | zero =>
    obtain ⟨n, hn, bad⟩ := failure
    have eq : n = 0 := by omega
    subst n
    exact ⟨0, Nat.le_refl 0, bad, fun k early => False.elim (Nat.not_lt_zero k early)⟩
  | succ bound ih =>
    by_cases earlier : ∃ n, n ≤ bound ∧ ¬ p n
    · obtain ⟨n, le, bad, before⟩ := ih earlier
      exact ⟨n, Nat.le_trans le (Nat.le_succ bound), bad, before⟩
    · obtain ⟨n, le, bad⟩ := failure
      have notEarlier : ¬ n ≤ bound := fun h => earlier ⟨n, h, bad⟩
      have eq : n = bound+1 := by omega
      subst n
      refine ⟨bound+1, Nat.le_refl _, bad, ?_⟩
      intro k hk
      by_cases good : p k
      · exact good
      · exact False.elim (earlier ⟨k, by omega, good⟩)

private theorem tail_take_prefix (word : List α) (n : Nat) :
    (word.take n).tail <+: word.tail := by
  cases word with
  | nil => simp
  | cons a rest =>
    cases n with
    | zero => simp
    | succ n => simpa using List.take_prefix n rest

/-- Keep the entire feasible seed and stop at the first bad prefix. Both
one-end deletions are feasible: deleting the last cell gives an earlier
prefix, and deleting the first gives a prefix of the feasible tail. -/
theorem shortest_bad_prefix (good : List α → Prop) (closed : PrefixClosed good)
    (word : List α) (seedLength : Nat)
    (seedGood : good (word.take seedLength)) (wordBad : ¬ good word)
    (tailGood : good word.tail) :
    ∃ n, seedLength < n ∧ n ≤ word.length ∧
      word.take seedLength <+: word.take n ∧
      ¬ good (word.take n) ∧
      good (word.take n).tail ∧ good (word.take n).dropLast ∧
      ∀ k, k < n → good (word.take k) := by
  obtain ⟨n, bounded, bad, allEarlier⟩ :=
    least_failure (fun k => good (word.take k)) word.length
      ⟨word.length, Nat.le_refl _, by simpa using wordBad⟩
  have afterSeed : seedLength < n := by
    by_cases early : n ≤ seedLength
    · exact False.elim (bad (closed (List.take_prefix_take_left early) seedGood))
    · omega
  have dropLastGood : good (word.take n).dropLast := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left bounded, List.take_take,
      Nat.min_eq_left (show n-1 ≤ n by omega)]
    exact allEarlier (n-1) (by omega)
  exact ⟨n, afterSeed, bounded, List.take_prefix_take_left (Nat.le_of_lt afterSeed),
    bad, closed (tail_take_prefix word n) tailGood, dropLastGood, allEarlier⟩

/-- Distinct fixed-length seeds remain distinct when recovered from longer
prefixes. The recovery map is just `take seedLength`. -/
theorem retained_seed_injective (seed : Index → List α) (retain : Index → List α)
    (seedLength : Nat) (fixedLength : ∀ x, (seed x).length = seedLength)
    (kept : ∀ x, seed x <+: retain x)
    (different : ∀ ⦃x y⦄, seed x = seed y → x = y) :
    ∀ ⦃x y⦄, retain x = retain y → x = y := by
  have recovered : ∀ x, (retain x).take seedLength = seed x := by
    intro x
    obtain ⟨suffix, eq⟩ := kept x
    rw [← eq, ← fixedLength x]
    simp
  intro x y equal
  apply different
  rw [← recovered x, ← recovered y, equal]

/-- True is a north step and false is a south step. -/
def walkHeight (steps : List Bool) : Int :=
  (steps.map (fun north => if north then (1 : Int) else -1)).sum

private theorem walkHeight_append_north (before : List Bool) :
    walkHeight (before ++ [true]) = walkHeight before + 1 := by
  induction before with
  | nil => decide
  | cons step rest ih =>
    simp only [List.cons_append, walkHeight, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- An excursion whose prefix heights are all nonpositive cannot step
north directly after any height-zero prefix. -/
theorem no_north_after_zero (word before : List Bool)
    (nonpositive : ∀ pre, pre <+: word → walkHeight pre ≤ 0)
    (zeroHeight : walkHeight before = 0) :
    ¬ (before ++ [true] <+: word) := by
  intro isPrefix
  have bound := nonpositive _ isPrefix
  have north := walkHeight_append_north before
  omega

/-- An equal-length full prefix match cannot survive reversal and a
disagreement at one specified letter. The suffixes can differ too. -/
theorem flipped_reverse_not_prefix (before after₁ after₂ : List Bool) (north : Bool)
    (equalLength : after₁.length = after₂.length) :
    ¬ ((before ++ north :: after₁).reverse <+: (before ++ (!north) :: after₂).reverse) := by
  intro matchAll
  have totalLength : (before ++ north :: after₁).reverse.length =
      (before ++ (!north) :: after₂).reverse.length := by
    simp [equalLength]
  have eq := matchAll.eq_of_length totalLength
  have original : before ++ north :: after₁ = before ++ (!north) :: after₂ := by
    simpa using congrArg List.reverse eq
  have letters := (List.append_cancel_left original)
  cases north <;> simp at letters

end MapFolding.MinimalFactors
