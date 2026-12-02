import Std

/-!
Rank obstructions and size arithmetic for monotone packets. The local
theorems assume the indicated edges and rank comparisons explicitly.
-/

namespace MapFolding.MonotonePackets

def Alternates (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

/-- A C edge with one endpoint in each neighboring A-gap alternates
with both A edges. Since the two A-edges use opposite pages, one of the
crossings is on the C edge's own page. -/
theorem consecutive_gaps_cannot_share_hinge {ap a an cl cr : Nat}
    (lowGap : ap < cl ∧ cl < a) (highGap : a < cr ∧ cr < an)
    (leftPage rightPage cPage : Bool) (alternating : leftPage ≠ rightPage)
    (leftValid : leftPage = cPage → ¬ Alternates ap a cl cr)
    (rightValid : rightPage = cPage → ¬ Alternates a an cl cr) : False := by
  have crossLeft : Alternates ap a cl cr := Or.inl ⟨lowGap.1,lowGap.2,highGap.1⟩
  have crossRight : Alternates a an cl cr := Or.inr ⟨lowGap.2,highGap.1,highGap.2⟩
  cases leftPage <;> cases rightPage <;> cases cPage
  all_goals first | exact leftValid rfl crossLeft | exact rightValid rfl crossRight |
    exact alternating rfl

private theorem adjacent_bracket (rank : Nat → Nat) (cut start distance : Nat)
    (below : rank start < cut) (above : cut < rank (start+distance))
    (distinct : ∀ j, rank j ≠ cut) :
    ∃ j, start ≤ j ∧ j+1 ≤ start+distance ∧ rank j < cut ∧ cut < rank (j+1) := by
  induction distance generalizing start with
  | zero => simp at above; omega
  | succ d ih =>
    by_cases nextBelow : rank (start+1) < cut
    · have endEq : start+1+d = start+(d+1) := by omega
      obtain ⟨j,lo,hi,lowRank,highRank⟩ :=
        ih (start+1) nextBelow (by simpa only [endEq] using above)
      exact ⟨j,by omega,by omega,lowRank,highRank⟩
    · have neq := distinct (start+1)
      exact ⟨start,by omega,by omega,below,by omega⟩

/-- If an increasing C chain meets both consecutive A gaps, adjacent
C cells straddle the common A endpoint and force a crossing. -/
theorem two_gaps_cannot_both_contain_chain (rank : Nat → Nat)
    (ordered : ∀ i j, i ≤ j → rank i ≤ rank j)
    {ap a an start distance : Nat}
    (first : ap < rank start ∧ rank start < a)
    (last : a < rank (start+distance) ∧ rank (start+distance) < an)
    (distinct : ∀ j, rank j ≠ a)
    (leftPage rightPage : Bool) (cPage : Nat → Bool) (alternating : leftPage ≠ rightPage)
    (leftValid : ∀ j, start ≤ j → j+1 ≤ start+distance → leftPage = cPage j →
      ¬ Alternates ap a (rank j) (rank (j+1)))
    (rightValid : ∀ j, start ≤ j → j+1 ≤ start+distance → rightPage = cPage j →
      ¬ Alternates a an (rank j) (rank (j+1))) : False := by
  obtain ⟨j,lo,hi,lower,higher⟩ := adjacent_bracket rank a start distance first.2 last.1 distinct
  exact consecutive_gaps_cannot_share_hinge
    ⟨Nat.lt_of_lt_of_le first.1 (ordered start j lo),lower⟩
    ⟨higher,Nat.lt_of_le_of_lt (ordered (j+1) (start+distance) hi) last.2⟩
    leftPage rightPage (cPage j) alternating (leftValid j lo hi) (rightValid j lo hi)

/-- Two longitudinal boundaries two positions apart use the same page. -/
theorem boundaries_two_apart_same_page (j : Nat) : (j+2)%2 = j%2 := by omega

/-- With the distant endpoint comparisons, an overlap of the two
middle ranks makes the two same-page edges alternate. -/
theorem distant_separation_rules_out_overlap {yprev xnext ycur xafter : Nat}
    (earlier : yprev < xnext) (later : ycur < xafter)
    (distinct : xnext ≠ ycur)
    (valid : ¬ Alternates yprev ycur xnext xafter) : ycur < xnext := by
  unfold Alternates at valid
  omega

/-- A disjoint layout of four-column windows is longer than the
dirty-window budget once the original run exceeds 12k+29. -/
theorem four_window_count {t k : Nat} (long : 12*k+29 < t) :
    3*k+6 < (t-2)/4 := by omega

/-- Both parity representatives have more disjoint pairs of interior
columns than the dirty-window budget. -/
theorem two_window_count_after_shrinking (k kept : Nat)
    (shortensTo : kept = 12*k+28 ∨ kept = 12*k+29) :
    3*k+6 < (kept-2)/2 := by omega

/-- Select the largest listed representative with the original parity.
The preserved parity can equivalently be written as a two-column deletion count. -/
theorem choose_parity_representative (k t : Nat) (long : 12*k+29 < t) :
    ∃ kept removed,
      (kept = 12*k+28 ∨ kept = 12*k+29) ∧
      t = kept+2*removed ∧ 0 < removed ∧ 3*k+6 < (kept-2)/2 := by
  -- Natural subtraction in the implementation uses a signed difference.
  -- Use the equivalent nonnegative distance to recover its parity.
  let kept := 12*k+29 - (t-(12*k+29))%2
  have window : kept = 12*k+28 ∨ kept = 12*k+29 := by dsimp [kept]; omega
  refine ⟨kept,(t-kept)/2,window,?_,?_,two_window_count_after_shrinking k kept window⟩
  · dsimp [kept]; omega
  · dsimp [kept]; omega

/-- An enumerated sequence of disjoint windows has a clean one whenever
there are more windows than dirty flags. -/
theorem clean_window_exists (dirtyWindow : List Bool) (budget : Nat)
    (dirty : dirtyWindow.count true ≤ budget) (more : budget < dirtyWindow.length) :
    false ∈ dirtyWindow := by
  by_cases clean : false ∈ dirtyWindow
  · exact clean
  · have allTrue : ∀ x ∈ dirtyWindow, x == true := by
      intro x appears
      cases x with
      | false => exact False.elim (clean appears)
      | true => rfl
    have markedAll : dirtyWindow.count true = dirtyWindow.length := by
      rw [List.count_eq_countP]
      exact List.countP_eq_length.mpr allTrue
    omega

theorem clean_four_window (flags : List Bool) {k t : Nat} (long : 12*k+29 < t)
    (count : flags.length = (t-2)/4) (dirty : flags.count true ≤ 3*k+6) :
    false ∈ flags :=
  clean_window_exists flags (3*k+6) dirty (by rw [count]; exact four_window_count long)

theorem clean_two_window (flags : List Bool) {k kept : Nat}
    (shortensTo : kept = 12*k+28 ∨ kept = 12*k+29)
    (count : flags.length = (kept-2)/2) (dirty : flags.count true ≤ 3*k+6) :
    false ∈ flags :=
  clean_window_exists flags (3*k+6) dirty
    (by rw [count]; exact two_window_count_after_shrinking k kept shortensTo)

end MapFolding.MonotonePackets
