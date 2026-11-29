import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace PalletLoading

/-- An empty residue row and column fix the additive correction in every cell. -/
theorem residueWasteFromEmptyCross {I J : Type} (u p : I → Int) (v q : J → Int)
    (waste : I → J → Int) (i₀ : I) (j₀ : J)
    (hform : ∀ i j, waste i j = u i * v j - p i - q j)
    (hrow : ∀ j, waste i₀ j = 0) (hcol : ∀ i, waste i j₀ = 0) (i : I) (j : J) :
    waste i j = (u i - u i₀) * (v j - v j₀) := by
  calc
    waste i j = waste i j - waste i j₀ - waste i₀ j + waste i₀ j₀ := by
      simp [hrow, hcol]
    _ = (u i - u i₀) * (v j - v j₀) := by
      simp only [hform]
      ring

/-- With both residue levels present, the two empty anchors must have matching levels. -/
theorem residueWasteAnchorLevels {I J : Type} (u : I → Int) (v : J → Int)
    (waste : I → J → Int) (i₀ : I) (j₀ : J) (a b : Int)
    (hform : ∀ i j, waste i j = (u i - u i₀) * (v j - v j₀))
    (hnonneg : ∀ i j, 0 ≤ waste i j)
    (hui : u i₀ = a ∨ u i₀ = a + 1) (hvj : v j₀ = b ∨ v j₀ = b + 1)
    (uLow : ∃ i, u i = a) (uHigh : ∃ i, u i = a + 1)
    (vLow : ∃ j, v j = b) (vHigh : ∃ j, v j = b + 1) :
    (u i₀ = a ∧ v j₀ = b) ∨ (u i₀ = a + 1 ∧ v j₀ = b + 1) := by
  rcases hui with hu | hu <;> rcases hvj with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · obtain ⟨i, hi⟩ := uHigh
    obtain ⟨j, hj⟩ := vLow
    have h := hnonneg i j
    rw [hform, hi, hj, hu, hv] at h
    have heq : (a + 1 - a) * (b - (b + 1)) = -1 := by ring
    rw [heq] at h
    omega
  · obtain ⟨i, hi⟩ := uLow
    obtain ⟨j, hj⟩ := vHigh
    have h := hnonneg i j
    rw [hform, hi, hj, hu, hv] at h
    have heq : (a - (a + 1)) * (b + 1 - b) = -1 := by ring
    rw [heq] at h
    omega
  · exact Or.inr ⟨hu, hv⟩

private theorem sumConstantMul {J : Type} (f : J → Int) (c : Int) (js : List J) :
    (js.map (fun j => c * f j)).sum = c * (js.map f).sum := by
  induction js with
  | nil => simp
  | cons j js ih => simp [ih, Int.mul_add]

private theorem sumShiftedLow {I : Type} (u : I → Int) (a : Int) (is : List I)
    (hlevels : ∀ i, u i = a ∨ u i = a + 1) :
    (is.map (fun i => u i - (a + 1))).sum =
      -((is.countP (fun i => decide (u i = a)) : Nat) : Int) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rcases hlevels i with hi | hi
    · simp [List.countP_cons, ih, hi]
    · have hne : u i ≠ a := by omega
      simp [List.countP_cons, ih, hi, hne]

/-- If both empty anchors are high, the total waste is the size of the low-low block.
The index lists can each enumerate their residue set once. -/
theorem residueWasteTotalOfHighAnchors {I J : Type} (u : I → Int) (v : J → Int)
    (waste : I → J → Int) (i₀ : I) (j₀ : J) (a b : Int) (is : List I) (js : List J)
    (hform : ∀ i j, waste i j = (u i - u i₀) * (v j - v j₀))
    (hu : u i₀ = a + 1) (hv : v j₀ = b + 1)
    (huLevels : ∀ i, u i = a ∨ u i = a + 1)
    (hvLevels : ∀ j, v j = b ∨ v j = b + 1) :
    (is.map (fun i => (js.map (waste i)).sum)).sum =
      (is.countP (fun i => decide (u i = a)) : Int) *
      (js.countP (fun j => decide (v j = b)) : Int) := by
  have hrows : ∀ i, (js.map (waste i)).sum =
      (js.map (fun j => v j - (b + 1))).sum * (u i - (a + 1)) := by
    intro i
    have hrow : waste i = fun j => (u i - (a + 1)) * (v j - (b + 1)) := by
      funext j
      rw [hform, hu, hv]
    rw [hrow, sumConstantMul, Int.mul_comm]
  simp only [hrows, sumConstantMul]
  rw [sumShiftedLow v b js hvLevels, sumShiftedLow u a is huLevels]
  ring

/-- High anchors are impossible when the low-low block has more cells than the waste. -/
theorem residueWasteExcludesHighAnchors {I J : Type} (u : I → Int) (v : J → Int)
    (waste : I → J → Int) (i₀ : I) (j₀ : J) (a b : Int) (is : List I) (js : List J)
    (hform : ∀ i j, waste i j = (u i - u i₀) * (v j - v j₀))
    (huLevels : ∀ i, u i = a ∨ u i = a + 1)
    (hvLevels : ∀ j, v j = b ∨ v j = b + 1)
    (hsmall : (is.map (fun i => (js.map (waste i)).sum)).sum <
      (is.countP (fun i => decide (u i = a)) : Int) *
      (js.countP (fun j => decide (v j = b)) : Int)) :
    ¬ (u i₀ = a + 1 ∧ v j₀ = b + 1) := by
  rintro ⟨hu, hv⟩
  rw [residueWasteTotalOfHighAnchors u v waste i₀ j₀ a b is js hform hu hv huLevels hvLevels]
    at hsmall
  exact (Int.lt_irrefl _) hsmall

/-- If waste is too small for the low-low block, the waste board is exactly high-high. -/
theorem residueWasteHighBlock {I J : Type} (u p : I → Int) (v q : J → Int)
    (waste : I → J → Int) (i₀ : I) (j₀ : J) (a b : Int) (is : List I) (js : List J)
    (hform : ∀ i j, waste i j = u i * v j - p i - q j)
    (hrow : ∀ j, waste i₀ j = 0) (hcol : ∀ i, waste i j₀ = 0)
    (hnonneg : ∀ i j, 0 ≤ waste i j)
    (huLevels : ∀ i, u i = a ∨ u i = a + 1)
    (hvLevels : ∀ j, v j = b ∨ v j = b + 1)
    (uLow : ∃ i, u i = a) (uHigh : ∃ i, u i = a + 1)
    (vLow : ∃ j, v j = b) (vHigh : ∃ j, v j = b + 1)
    (hsmall : (is.map (fun i => (js.map (waste i)).sum)).sum <
      (is.countP (fun i => decide (u i = a)) : Int) *
      (js.countP (fun j => decide (v j = b)) : Int))
    (i : I) (j : J) :
    waste i j = if u i = a + 1 ∧ v j = b + 1 then 1 else 0 := by
  have hprod := residueWasteFromEmptyCross u p v q waste i₀ j₀ hform hrow hcol
  have hlevels := residueWasteAnchorLevels u v waste i₀ j₀ a b hprod hnonneg
    (huLevels i₀) (hvLevels j₀) uLow uHigh vLow vHigh
  have hnot := residueWasteExcludesHighAnchors u v waste i₀ j₀ a b is js hprod huLevels
    hvLevels hsmall
  obtain ⟨hu, hv⟩ := hlevels.resolve_right hnot
  rw [hprod, hu, hv]
  rcases huLevels i with hi | hi <;> rcases hvLevels j with hj | hj
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private theorem sumFunctionsAdd {I : Type} (xs : List I) (f g : I → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sumRowsSwap {I J : Type} (is : List I) (js : List J) (f : I → J → Int) :
    (is.map (fun i => (js.map (f i)).sum)).sum =
      (js.map (fun j => (is.map (fun i => f i j)).sum)).sum := by
  induction is with
  | nil =>
    induction js with
    | nil => simp
    | cons j js ih => simpa using ih
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumFunctionsAdd, ih]

private theorem sumNonneg {I : Type} (xs : List I) (f : I → Int) (hnonneg : ∀ x, 0 ≤ f x) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hnonneg x
    omega

private theorem valueZeroOfSumZero {I : Type} (xs : List I) (f : I → Int)
    (hnonneg : ∀ x, 0 ≤ f x) (hzero : (xs.map f).sum = 0) (x : I) (hx : x ∈ xs) :
    f x = 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hy := hnonneg y
    have ht := sumNonneg ys f hnonneg
    simp only [List.map_cons, List.sum_cons] at hzero
    rcases List.mem_cons.mp hx with hxy | hm
    · subst x
      omega
    · exact ih (by omega) hm

private theorem existsZeroOfSumLtLength {I : Type} (xs : List I) (f : I → Int)
    (hnonneg : ∀ x, 0 ≤ f x) (hsmall : (xs.map f).sum < (xs.length : Int)) :
    ∃ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp at hsmall
  | cons x xs ih =>
    by_cases hx : f x = 0
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have hfx := hnonneg x
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hsmall
      obtain ⟨y, hy, hzero⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hzero⟩

/-- A nonnegative integer residue table has an empty cross when its total is smaller than
both side lengths. Each list covers its index type, and may enumerate residues without repetition. -/
theorem residueWasteEmptyCross {I J : Type} (is : List I) (js : List J) (waste : I → J → Int)
    (his : ∀ i, i ∈ is) (hjs : ∀ j, j ∈ js)
    (hnonneg : ∀ i j, 0 ≤ waste i j)
    (hfewRows : (is.map (fun i => (js.map (waste i)).sum)).sum < (is.length : Int))
    (hfewCols : (is.map (fun i => (js.map (waste i)).sum)).sum < (js.length : Int)) :
    ∃ i₀ j₀, (∀ j, waste i₀ j = 0) ∧ (∀ i, waste i j₀ = 0) := by
  have hcols := sumRowsSwap is js waste
  rw [hcols] at hfewCols
  obtain ⟨i₀, _, hrow⟩ := existsZeroOfSumLtLength is _ (fun i => sumNonneg js _ (hnonneg i))
    hfewRows
  obtain ⟨j₀, _, hcol⟩ := existsZeroOfSumLtLength js _
    (fun j => sumNonneg is _ (fun i => hnonneg i j)) hfewCols
  refine ⟨i₀, j₀, ?_, ?_⟩
  · intro j
    exact valueZeroOfSumZero js _ (hnonneg i₀) hrow j (hjs j)
  · intro i
    exact valueZeroOfSumZero is _ (fun i => hnonneg i j₀) hcol i (his i)

/-- Distinct congruent vacancy coordinates are separated by at least the modulus. -/
theorem residueVacancyAxisSeparation {m x₁ x₂ : Int}
    (hmod : x₁ % m = x₂ % m) (hdistinct : x₁ ≠ x₂) :
    m.natAbs ≤ (x₁ - x₂).natAbs := by
  have hzero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  exact Int.natAbs_le_of_dvd_ne_zero (Int.dvd_iff_emod_eq_zero.mpr hzero) (by omega)

private theorem residueLevelCounts {I : Type} (is : List I) (u : I → Int) (a : Int)
    (hlevels : ∀ i, u i = a ∨ u i = a + 1) :
    is.length = is.countP (fun i => decide (u i = a)) +
      is.countP (fun i => decide (u i = a + 1)) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rcases hlevels i with hi | hi
    · simp [List.countP_cons, hi]
      omega
    · have hne : u i ≠ a := by omega
      simp [List.countP_cons, hi, hne]
      omega

private theorem residueLevelPresent {I : Type} (is : List I) (u : I → Int) (a : Int)
    (hcount : 0 < is.countP (fun i => decide (u i = a))) : ∃ i, u i = a := by
  induction is with
  | nil => simp at hcount
  | cons i is ih =>
    by_cases hi : u i = a
    · exact ⟨i, hi⟩
    · apply ih
      simpa [List.countP_cons, hi] using hcount

/-- In the separated-vacancy family, the high classes have sizes one and K in either
order, so a table with total K has exactly the high-high waste pattern. -/
theorem residueWasteOneByK {I J : Type} (is : List I) (js : List J) (m k : Nat)
    (u p : I → Int) (v q : J → Int) (waste : I → J → Int) (a b : Int)
    (his : ∀ i, i ∈ is) (hjs : ∀ j, j ∈ js)
    (him : is.length = m) (hjm : js.length = m) (hk : 0 < k) (hm : k + 2 ≤ m)
    (huLevels : ∀ i, u i = a ∨ u i = a + 1)
    (hvLevels : ∀ j, v j = b ∨ v j = b + 1)
    (hhigh : (is.countP (fun i => decide (u i = a + 1)) = 1 ∧
      js.countP (fun j => decide (v j = b + 1)) = k) ∨
      (is.countP (fun i => decide (u i = a + 1)) = k ∧
      js.countP (fun j => decide (v j = b + 1)) = 1))
    (hform : ∀ i j, waste i j = u i * v j - p i - q j)
    (hnonneg : ∀ i j, 0 ≤ waste i j)
    (htotal : (is.map (fun i => (js.map (waste i)).sum)).sum = (k : Int))
    (i : I) (j : J) : waste i j = if u i = a + 1 ∧ v j = b + 1 then 1 else 0 := by
  obtain ⟨i₀, j₀, hrow, hcol⟩ := residueWasteEmptyCross is js waste his hjs hnonneg
    (by rw [htotal, him]; omega) (by rw [htotal, hjm]; omega)
  have hui := residueLevelCounts is u a huLevels
  have hvj := residueLevelCounts js v b hvLevels
  apply residueWasteHighBlock u p v q waste i₀ j₀ a b is js hform hrow hcol hnonneg
    huLevels hvLevels
  · apply residueLevelPresent is
    omega
  · apply residueLevelPresent is
    omega
  · apply residueLevelPresent js
    omega
  · apply residueLevelPresent js
    omega
  · rw [htotal]
    rcases hhigh with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hil : (k : Int) < ↑(is.countP (fun i => decide (u i = a))) := by omega
      have hjl : (1 : Int) ≤ ↑(js.countP (fun j => decide (v j = b))) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hjl
        (Int.natCast_nonneg (is.countP (fun i => decide (u i = a))))
      rw [Int.mul_one] at hmul
      exact Int.lt_of_lt_of_le hil hmul
    · have hil : (1 : Int) ≤ ↑(is.countP (fun i => decide (u i = a))) := by omega
      have hjl : (k : Int) < ↑(js.countP (fun j => decide (v j = b))) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hil
        (Int.natCast_nonneg (js.countP (fun j => decide (v j = b))))
      rw [Int.one_mul] at hmul
      exact Int.lt_of_lt_of_le hjl hmul

/-- Along the side of a tile of length m, every horizontal or vertical residue
occurs at exactly one integral coordinate. -/
theorem residueOnceInTileSide {start m r : Int} (hm : 0 < m) (hr0 : 0 ≤ r) (hrm : r < m) :
    ∃! z : Int, start ≤ z ∧ z < start + m ∧ z % m = r := by
  let z := start + (r - start) % m
  have hz0 : start ≤ z := by
    have h := Int.emod_nonneg (r - start) (by omega : m ≠ 0)
    dsimp [z]
    omega
  have hzm : z < start + m := by
    have h := Int.emod_lt_of_pos (r - start) hm
    dsimp [z]
    omega
  have hzr : z % m = r := by
    dsimp [z]
    rw [Int.add_emod_emod]
    have h : start + (r - start) = r := by omega
    rw [h]
    exact Int.emod_eq_of_lt hr0 hrm
  refine ⟨z, ⟨hz0, hzm, hzr⟩, ?_⟩
  intro z' hz'
  by_contra hne
  obtain ⟨hz'0, hz'm, hz'r⟩ := hz'
  have hsep := residueVacancyAxisSeparation (hz'r.trans hzr.symm) hne
  omega

#print axioms residueWasteOneByK
#print axioms residueVacancyAxisSeparation
#print axioms residueOnceInTileSide

end PalletLoading
