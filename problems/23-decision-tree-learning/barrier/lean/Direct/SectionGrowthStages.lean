import Direct.SectionGrowthVisibility

/-!
# Repeated growth on the internal coordinates

For an ideal trial restricted to the internal coordinates, `tested_recovery`
recovers every relevant position in at most `r` stages. The stage argument
is separate from the graph search needed when exterior positions are also
eligible. All stacks are explicitly indexed by words on the accumulated set.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Growth

variable {H D Y : Type*} {r : ℕ}

/-- Stacking twice spans precisely the same rows as stacking the union.
The sets may overlap. -/
theorem rowSpace_stack_union (L : Word H → Block D r) (A C : Finset H) (h : Word H) :
    rowSpace (stack (stack L A) C h) = rowSpace (stack L (A ∪ C) h) := by
  apply le_antisymm
  · apply rowSpace_le
    rintro ⟨c, a, d⟩
    let u := writeBits A a (writeBits C c h)
    refine ⟨(readBits (A ∪ C) u, d), ?_⟩
    have same : writeBits (A ∪ C) (readBits (A ∪ C) u) h = u := by
      funext i
      by_cases ia : i ∈ A <;> by_cases ic : i ∈ C <;> simp [u, writeBits, readBits, ia, ic]
    exact congrArg (fun x => L x d) same
  · apply rowSpace_le
    rintro ⟨b, d⟩
    let u := writeBits (A ∪ C) b h
    refine ⟨(readBits C u, readBits A u, d), ?_⟩
    have same : writeBits A (readBits A u) (writeBits C (readBits C u) h) = u := by
      funext i
      by_cases ia : i ∈ A <;> by_cases ic : i ∈ C <;> simp [u, writeBits, readBits, ia, ic]
    exact congrArg (fun x => L x d) same

theorem writeBits_flip {C : Finset H} {i : H} (away : i ∉ C) (c : Word C) (h : Word H) :
    writeBits C c (flip i h) = flip i (writeBits C c h) := by
  funext j
  by_cases ji : j = i
  · subst j
    simp [writeBits, away]
  · rw [flip_other ji]
    simp only [writeBits, flip_other ji]

theorem stack_flip_mem (L : Word H → Block D r) {C : Finset H} {i : H} (inside : i ∈ C)
    (h : Word H) : stack L C h = stack L C (flip i h) := by
  have same (c : Word C) : writeBits C c h = writeBits C c (flip i h) := by
    funext j
    by_cases ji : j = i
    · subst j
      simp [writeBits, inside]
    · simp only [writeBits, flip_other ji]
  apply Matrix.ext
  rintro ⟨c, d⟩ j
  exact congrArg (fun x => L x d j) (same c)

variable [Fintype H]

theorem relevant_stack (L : Word H → Block D r) (C : Finset H) :
    relevant (stack L C) = relevant L \ C := by
  ext i
  rw [mem_sdiff, mem_relevant, mem_relevant]
  constructor
  · rintro ⟨h, diff⟩
    have away : i ∉ C := fun hi => diff (stack_flip_mem L hi h)
    refine ⟨?_, away⟩
    by_contra! same
    apply diff
    apply Matrix.ext
    rintro ⟨c, d⟩ j
    change L (writeBits C c h) d j = L (writeBits C c (flip i h)) d j
    rw [writeBits_flip away, same (writeBits C c h)]
  · rintro ⟨⟨h, diff⟩, away⟩
    refine ⟨h, fun bad => diff ?_⟩
    apply Matrix.ext
    intro d j
    have eq := congrArg (fun M : Block (Word C × D) r => M (readBits C h, d) j) bad
    change L (writeBits C (readBits C h) h) d j =
      L (writeBits C (readBits C h) (flip i h)) d j at eq
    rwa [writeBits_flip away, write_read] at eq

theorem height_stack_union (L : Word H → Block D r) (A C : Finset H) :
    height (stack (stack L A) C) = height (stack L (A ∪ C)) := by
  unfold height
  apply congrArg (fun f : Word H → ℕ => univ.sup f)
  funext h
  rw [rowRank, rowRank, rowSpace_stack_union]

theorem height_pos {L : Word H → Block D r} (pos : 0 < rowRank (allRows L)) :
    0 < height L := by
  by_contra! bound
  have bot (h : Word H) : rowSpace (L h) ≤ ⊥ := by
    apply le_of_eq
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((rank_le_height L h).trans bound))
  have zero : rowRank (allRows L) = 0 :=
    Submodule.finrank_eq_zero.mpr (le_bot_iff.mp (allRows_le L bot))
  exact (ne_of_gt pos) zero

theorem target_subset (L : Word H → Block D r) : target L ⊆ relevant L := by
  rw [target]
  split
  · exact Finset.Subset.refl _
  intro i hi
  obtain ⟨h, _, diff⟩ := mem_visible.mp hi
  exact mem_relevant.mpr ⟨h, diff⟩

/-- One ideal step on a known set of internal positions. -/
def advance (L : Word H → Block D r) (A : Finset H) : Finset H :=
  A ∪ target (stack L A)

theorem advance_subset {L : Word H → Block D r} {A : Finset H} (sub : A ⊆ relevant L) :
    advance L A ⊆ relevant L := by
  have bound := target_subset (stack L A)
  rw [relevant_stack] at bound
  exact union_subset sub (bound.trans sdiff_subset)

theorem advance_full {L : Word H → Block D r} {A : Finset H} (sub : A ⊆ relevant L)
    (done : height (stack L A) = r) : advance L A = relevant L := by
  rw [advance, target, if_pos done, relevant_stack, union_sdiff_of_subset sub]

theorem advance_fixed (L : Word H → Block D r) : advance L (relevant L) = relevant L :=
  Finset.Subset.antisymm (advance_subset (Finset.Subset.refl _)) subset_union_left

/-- Strict growth of the maximum rank from the actual set `A` to its union
with the new visible coordinates. -/
theorem advance_growth {L : Word H → Block D r} {A : Finset H}
    (full : rowRank (allRows L) = r) (below : height (stack L A) < r) :
    height (stack L A) < height (stack L (advance L A)) := by
  have stacked : rowRank (allRows (stack L A)) = r := by
    rw [rowRank, allRows_stack]
    exact full
  rw [advance, target, if_neg (ne_of_lt below), ← height_stack_union]
  exact growth stacked below

/-- Each stage either raises the maximum rank or returns every remaining
relevant coordinate. One last stage suffices at full rank. -/
theorem iterate_advance {L : Word H → Block D r} {A : Finset H} {n : ℕ}
    (full : rowRank (allRows L) = r) (sub : A ⊆ relevant L)
    (steps : r < height (stack L A) + n) :
    (advance L)^[n] A = relevant L := by
  induction n generalizing A with
  | zero =>
    have cap := height_le (stack L A)
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases done : height (stack L A) = r
    · rw [advance_full sub done]
      exact Function.iterate_fixed (advance_fixed L) n
    apply ih (advance_subset sub)
    have gain := advance_growth full (lt_of_le_of_ne (height_le (stack L A)) done)
    omega

theorem recovery {L : Word H → Block D r} (full : rowRank (allRows L) = r) (pos : 0 < r) :
    (advance L)^[r] ∅ = relevant L := by
  apply iterate_advance full (empty_subset _)
  have rank : rowRank (allRows (stack L ∅)) = r := by
    rw [rowRank, allRows_stack]
    exact full
  have start := height_pos (L := stack L ∅) (by rw [rank]; exact pos)
  omega

/-- The projected counts alone give the same internal steps. Exterior
positions are not included in the candidate set of this theorem. -/
theorem tested_recovery [Fintype Y] [Nonempty Y] {L : Word H → Block D r}
    {P : Y → Projection r} {w T n : ℕ} (width : Fintype.card H ≤ w)
    (dense : Fintype.card Y ≤ 2 ^ T * (good P).card) (threshold : 2 ^ (w + T) ≤ n)
    (full : rowRank (allRows L) = r) (pos : 0 < r) :
    (fun A => A ∪ tested (stack L A) P n)^[r] ∅ = relevant L := by
  have step : (fun A => A ∪ tested (stack L A) P n) = advance L := by
    funext A
    rw [tested_eq_target _ width dense threshold, advance]
  rw [step]
  exact recovery full pos

variable [Fintype Y]

/-- The largest rank passing the frequency test. This uses only the
observed matrices, with no access to the coefficient family. -/
def detectedRank (M : Word H → Y → Block D r) (n : ℕ) : ℕ :=
  ((range (r + 1)).filter fun k => Fintype.card (Word H × Y) ≤
    n * (pairs fun h y => k ≤ rowRank (M h y)).card).sup id

def detectedBits (M : Word H → Y → Block D r) (n : ℕ) : Finset H :=
  univ.filter fun i => Fintype.card (Word H × Y) ≤ n * (pairs fun h y =>
    (detectedRank M n = r ∨ detectedRank M n ≤ rowRank (M h y)) ∧
      M h y ≠ M (flip i h) y).card

variable [Nonempty Y]

theorem detectedRank_eq (L : Word H → Block D r) {P : Y → Projection r} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) :
    detectedRank (fun h y => L h * P y) n = height L := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    exact (rank_threshold L width dense threshold k).mp (mem_filter.mp hk).2
  · apply Finset.le_sup (f := id) (b := height L)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (height_le L)),
      (rank_threshold L width dense threshold _).mpr le_rfl⟩

theorem detectedBits_eq (L : Word H → Block D r) {P : Y → Projection r} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) :
    detectedBits (fun h y => L h * P y) n = tested L P n := by
  simp only [detectedBits, detectedRank_eq L width dense threshold, tested, marks]

/-- Stacking the observed matrices and computing both tests from those
matrices suffices when the candidates are restricted to internal positions. -/
theorem detected_recovery {L : Word H → Block D r} {P : Y → Projection r}
    {M : Word H → Y → Block D r} (factor : ∀ h y, M h y = L h * P y)
    {w T n : ℕ} (width : Fintype.card H ≤ w)
    (dense : Fintype.card Y ≤ 2 ^ T * (good P).card) (threshold : 2 ^ (w + T) ≤ n)
    (full : rowRank (allRows L) = r) (pos : 0 < r) :
    (fun A => A ∪ detectedBits (fun h y => stack (fun z => M z y) A h) n)^[r] ∅ =
      relevant L := by
  have step : (fun A => A ∪ detectedBits (fun h y => stack (fun z => M z y) A h) n) =
      (fun A => A ∪ tested (stack L A) P n) := by
    funext A
    simp only [factor, stack_mul]
    rw [detectedBits_eq (stack L A) width dense threshold]
  rw [step]
  exact tested_recovery width dense threshold full pos

end Direct.Section.Growth
