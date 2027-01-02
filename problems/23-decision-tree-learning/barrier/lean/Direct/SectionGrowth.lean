import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Pi

/-!
# Growth of the row set

A word on the remaining internal coordinates `H` indexes a rational coefficient
matrix. Its rows are indexed by `D`, usually the words on the coordinates already
chosen. `stack L C` moves all assignments on `C` into the row index. It still
takes a word on `H`, ignoring that word on `C`.

`growth` proves the strict increase in (3) of the block argument. Visibility
uses single-bit changes after zeroing matrices of less than maximal rank.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Growth

abbrev Word (H : Type*) := H → Bool
abbrev Block (D : Type*) (r : ℕ) := Matrix D (Fin r) ℚ

variable {H D D' : Type*} {r : ℕ}

/-- The row rank is the dimension of the span of the actual rows. -/
def rowSpace (A : Block D r) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ (Set.range A.row)

def rowRank (A : Block D r) := Module.finrank ℚ (rowSpace A)

theorem row_mem (A : Block D r) (d : D) : A.row d ∈ rowSpace A :=
  Submodule.subset_span (Set.mem_range_self d)

theorem rowSpace_le {A : Block D r} {B : Block D' r}
    (occurs : ∀ d, ∃ d', B.row d' = A.row d) : rowSpace A ≤ rowSpace B := by
  apply Submodule.span_mono
  rintro _ ⟨d, rfl⟩
  exact occurs d

theorem rowRank_le (A : Block D r) : rowRank A ≤ r :=
  (Submodule.finrank_le (rowSpace A)).trans (by simp [Module.finrank_pi])

@[simp] theorem rowRank_zero : rowRank (0 : Block D r) = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl⟩
  exact Submodule.zero_mem _

theorem rowRank_of_units (A : Block D r) (units : ∀ j, ∃ d, A.row d = Pi.single j 1) :
    rowRank A = r := by
  have full : ⊤ ≤ rowSpace A := by
    rw [← (Pi.basisFun ℚ (Fin r)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply]
    exact units j
  have top : rowSpace A = ⊤ := le_antisymm le_top full
  rw [rowRank, top]
  simp [Module.finrank_pi]

def flip (i : H) (h : Word H) : Word H := Function.update h i (!(h i))

@[simp] theorem flip_same (i : H) (h : Word H) : flip i h i = !(h i) :=
  Function.update_self _ _ _

theorem flip_other {i j : H} (ne : j ≠ i) (h : Word H) : flip i h j = h j :=
  Function.update_of_ne ne _ _

@[simp] theorem flip_twice (i : H) (h : Word H) : flip i (flip i h) = h := by
  funext j
  by_cases eq : j = i
  · subst j
    simp
  · rw [flip_other eq, flip_other eq]

/-- Replacement of just the named positions. -/
def writeBits (C : Finset H) (c : Word C) (h : Word H) : Word H :=
  fun i => if hi : i ∈ C then c ⟨i, hi⟩ else h i

def readBits (C : Finset H) (h : Word H) : Word C := fun i => h i.val

@[simp] theorem write_read (C : Finset H) (h : Word H) :
    writeBits C (readBits C h) h = h := by
  funext i
  by_cases hi : i ∈ C <;> simp [writeBits, readBits, hi]

def stack (L : Word H → Block D r) (C : Finset H) (h : Word H) :
    Block (Word C × D) r :=
  Matrix.of fun cd => L (writeBits C cd.1 h) cd.2

def allRows (L : Word H → Block D r) : Block (Word H × D) r :=
  Matrix.of fun hd => L hd.1 hd.2

theorem rows_in_stack (L : Word H → Block D r) (C : Finset H) (h : Word H) (c : Word C) :
    rowSpace (L (writeBits C c h)) ≤ rowSpace (stack L C h) :=
  rowSpace_le fun d => ⟨(c, d), rfl⟩

theorem rows_le_stack (L : Word H → Block D r) (C : Finset H) (h : Word H) :
    rowSpace (L h) ≤ rowSpace (stack L C h) := by
  simpa only [write_read] using rows_in_stack L C h (readBits C h)

theorem allRows_le (L : Word H → Block D r) {S : Submodule ℚ (Fin r → ℚ)}
    (sub : ∀ h, rowSpace (L h) ≤ S) : rowSpace (allRows L) ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨h, d⟩, rfl⟩
  exact sub h (row_mem (L h) d)

theorem allRows_stack (L : Word H → Block D r) (C : Finset H) :
    rowSpace (allRows (stack L C)) = rowSpace (allRows L) := by
  apply le_antisymm
  · apply rowSpace_le
    rintro ⟨h, c, d⟩
    exact ⟨(writeBits C c h, d), rfl⟩
  · apply rowSpace_le
    rintro ⟨h, d⟩
    refine ⟨(h, readBits C h, d), ?_⟩
    change L (writeBits C (readBits C h) h) d = L h d
    rw [write_read]

variable [Fintype H]

/-- The positions at which some single-bit flip changes the given function. -/
def relevant {α : Type*} (f : Word H → α) : Finset H :=
  univ.filter fun i => ∃ h, f h ≠ f (flip i h)

theorem mem_relevant {α : Type*} {f : Word H → α} {i : H} :
    i ∈ relevant f ↔ ∃ h, f h ≠ f (flip i h) := by
  simp only [relevant, mem_filter, mem_univ, true_and]

/-- Single-bit invariance extends to any simultaneous changes outside the
relevant set. The induction removes one possible disagreement at a time. -/
theorem agree_relevant {α : Type*} (f : Word H → α) (x y : Word H)
    (agree : ∀ i ∈ relevant f, x i = y i) : f x = f y := by
  suffices ∀ S : Finset H, (∀ i ∉ S, x i = y i) → f x = f y from
    this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty =>
    intro rest
    exact congrArg f (funext fun i => rest i (by simp))
  | @insert i S _ ih =>
    intro rest
    by_cases eq : x i = y i
    · apply ih x agree
      intro j hj
      by_cases ji : j = i
      · exact ji.symm ▸ eq
      · exact rest j (by simp [ji, hj])
    have away : i ∉ relevant f := fun hi => eq (agree i hi)
    have same : f x = f (flip i x) :=
      Classical.byContradiction fun bad => away (mem_relevant.mpr ⟨x, bad⟩)
    refine same.trans (ih (flip i x) ?_ ?_)
    · intro j hj
      have ji : j ≠ i := fun e => away (e ▸ hj)
      exact (flip_other ji x).trans (agree j hj)
    · intro j hj
      by_cases ji : j = i
      · subst j
        rw [flip_same]
        cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at eq ⊢
      · exact (flip_other ji x).trans (rest j (by simp [ji, hj]))

/-- Largest rank at the current choice of row coordinates. -/
def height (L : Word H → Block D r) := univ.sup fun h => rowRank (L h)

theorem rank_le_height (L : Word H → Block D r) (h : Word H) :
    rowRank (L h) ≤ height L :=
  le_sup (f := fun h => rowRank (L h)) (mem_univ h)

theorem attains_height (L : Word H → Block D r) : ∃ h, rowRank (L h) = height L := by
  obtain ⟨h, _, e⟩ := univ.exists_mem_eq_sup univ_nonempty (fun h => rowRank (L h))
  exact ⟨h, e.symm⟩

theorem height_le (L : Word H → Block D r) : height L ≤ r :=
  Finset.sup_le fun h _ => rowRank_le (L h)

theorem height_le_stack (L : Word H → Block D r) (C : Finset H) :
    height L ≤ height (stack L C) :=
  Finset.sup_le fun h _ => (Submodule.finrank_mono (rows_le_stack L C h)).trans
    (rank_le_height (stack L C) h)

def trim (L : Word H → Block D r) (h : Word H) : Block D r :=
  if rowRank (L h) = height L then L h else 0

def visible (L : Word H → Block D r) := relevant (trim L)

theorem trim_eq_at_max (L : Word H → Block D r) {x y : Word H}
    (hx : rowRank (L x) = height L) : trim L x = trim L y ↔ L x = L y := by
  by_cases hy : rowRank (L y) = height L
  · simp only [trim, if_pos hx, if_pos hy]
  rw [trim, trim, if_pos hx, if_neg hy]
  constructor
  · intro bad
    rw [bad, rowRank_zero] at hx
    exact (hy (le_antisymm (rank_le_height L y) (hx ▸ Nat.zero_le _))).elim
  · intro eq
    exact (hy (eq ▸ hx)).elim

/-- A visible flip can always be oriented from a maximal-rank endpoint. -/
theorem mem_visible {L : Word H → Block D r} {i : H} :
    i ∈ visible L ↔ ∃ h, rowRank (L h) = height L ∧ L h ≠ L (flip i h) := by
  rw [visible, mem_relevant]
  constructor
  · rintro ⟨h, diff⟩
    by_cases full : rowRank (L h) = height L
    · exact ⟨h, full, fun e => diff ((trim_eq_at_max L full).mpr e)⟩
    by_cases other : rowRank (L (flip i h)) = height L
    · refine ⟨flip i h, other, ?_⟩
      rw [flip_twice]
      exact fun e => diff ((trim_eq_at_max L other).mpr e).symm
    exact (diff (by simp only [trim, if_neg full, if_neg other])).elim
  · rintro ⟨h, full, diff⟩
    exact ⟨h, fun e => diff ((trim_eq_at_max L full).mp e)⟩

/-- Every stack contains the very same maximal matrix if it ranges over
all visible coordinates. -/
theorem fixed_slice {L : Word H → Block D r} {C : Finset H}
    (cover : visible L ⊆ C) {x : Word H} (full : rowRank (L x) = height L) (h : Word H) :
    L (writeBits C (readBits C x) h) = L x := by
  apply Eq.symm
  apply (trim_eq_at_max L full).mp
  apply agree_relevant
  intro i hi
  simp [writeBits, readBits, cover hi]

/-- Growth holds for any superset of the single-bit visible positions
and any total rank strictly larger than the current maximum. -/
theorem growth_of_cover {L : Word H → Block D r} {C : Finset H}
    (cover : visible L ⊆ C) (gap : height L < rowRank (allRows L)) :
    height L < height (stack L C) := by
  obtain ⟨x, full⟩ := attains_height L
  by_contra! bound
  have sub (h : Word H) : rowSpace (L x) ≤ rowSpace (stack L C h) := by
    have inside := rows_in_stack L C h (readBits C x)
    rw [fixed_slice cover full h] at inside
    exact inside
  have contained (h : Word H) : rowSpace (L h) ≤ rowSpace (L x) := by
    have le : rowRank (stack L C h) ≤ rowRank (L x) :=
      (rank_le_height _ h).trans (bound.trans full.ge)
    rw [Submodule.eq_of_le_of_finrank_le (sub h) le]
    exact rows_le_stack L C h
  exact (not_le_of_gt gap) ((Submodule.finrank_mono (allRows_le L contained)).trans full.le)

/-- Observation (3) when the full coefficient matrix has rank `r`. -/
theorem growth {L : Word H → Block D r} (full : rowRank (allRows L) = r)
    (below : height L < r) : height L < height (stack L (visible L)) :=
  growth_of_cover (Finset.Subset.refl _) (full.symm ▸ below)

/-- In the section factorization the selected internal words supply all
standard unit rows, which already certify the full rank hypothesis. -/
theorem growth_of_unit_rows {L : Word H → Block D r}
    (units : ∀ j, ∃ h d, (L h).row d = Pi.single j 1) (below : height L < r) :
    height L < height (stack L (visible L)) := by
  refine growth (rowRank_of_units (allRows L) ?_) below
  intro j
  obtain ⟨h, d, e⟩ := units j
  exact ⟨(h, d), e⟩

end Direct.Section.Growth
