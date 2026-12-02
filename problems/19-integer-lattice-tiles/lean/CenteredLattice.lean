import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinatewise nearest representatives for the fixed lattice `ℤⁿ`. -/

open scoped BigOperators

namespace IntegerLatticeTiles

noncomputable def nearestInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

noncomputable def centered (x : ℝ) : ℝ := x - (nearestInt x : ℝ)

theorem centered_bounds (x : ℝ) : -(1 / 2) ≤ centered x ∧ centered x < 1 / 2 := by
  have lower := Int.floor_le (x + 1 / 2)
  have upper := Int.lt_floor_add_one (x + 1 / 2)
  unfold centered nearestInt
  constructor <;> linarith

theorem centered_eq_self (x : ℝ) (lower : -(1 / 2) ≤ x) (upper : x < 1 / 2) :
    centered x = x := by
  have hfloor : nearestInt x = 0 := by
    unfold nearestInt
    apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  simp [centered, hfloor]

theorem centered_add_int (x : ℝ) (k : ℤ) : centered (x + k) = centered x := by
  unfold centered nearestInt
  rw [show x + (k : ℝ) + 1 / 2 = x + 1 / 2 + (k : ℝ) by ring,
    Int.floor_add_intCast, Int.cast_add]
  ring

theorem centered_sq_le (x : ℝ) (k : ℤ) : centered x ^ 2 ≤ (x - (k : ℝ)) ^ 2 := by
  obtain ⟨lower, upper⟩ := centered_bounds x
  have difference : x - (k : ℝ) = centered x - ((k - nearestInt x : ℤ) : ℝ) := by
    push_cast
    unfold centered
    ring
  rw [difference]
  generalize k - nearestInt x = j
  rcases lt_trichotomy j 0 with negative | zero | positive
  · have bound : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have product := mul_nonneg (show 0 ≤ -(j : ℝ) by linarith)
      (show 0 ≤ 2 * centered x - (j : ℝ) by linarith)
    nlinarith only [product]
  · simp [zero]
  · have bound : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have product := mul_nonneg (show 0 ≤ (j : ℝ) by linarith)
      (show 0 ≤ (j : ℝ) - 2 * centered x by linarith)
    nlinarith only [product]

theorem centered_sq_le_quarter (x : ℝ) : centered x ^ 2 ≤ 1 / 4 := by
  obtain ⟨lower, upper⟩ := centered_bounds x
  have product := mul_nonneg (show 0 ≤ centered x + 1 / 2 by linarith)
    (show 0 ≤ 1 / 2 - centered x by linarith)
  nlinarith only [product]

/-- The squared Euclidean distance to an integer vector. -/
noncomputable def squaredDistance {n : ℕ} (x : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, (x i - (z i : ℝ)) ^ 2

/-- The sum of the squared centered coordinates is attained and is minimal. -/
theorem least_squaredDistance {n : ℕ} (x : Fin n → ℝ) :
    IsLeast (Set.range (squaredDistance x)) (∑ i, centered (x i) ^ 2) := by
  constructor
  · exact ⟨fun i => nearestInt (x i), rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact Finset.sum_le_sum (fun i _ => centered_sq_le (x i) (z i))

/-- Squared covering bound for the standard integer lattice. -/
theorem nearest_squaredDistance_le {n : ℕ} (x : Fin n → ℝ) :
    squaredDistance x (fun i => nearestInt (x i)) ≤ (n : ℝ) / 4 := by
  calc
    squaredDistance x (fun i => nearestInt (x i)) = ∑ i, centered (x i) ^ 2 := rfl
    _ ≤ ∑ _ : Fin n, (1 / 4 : ℝ) :=
      Finset.sum_le_sum (fun i _ => centered_sq_le_quarter (x i))
    _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- Every representative of the half-integer coset has squared norm at least `n / 4`. -/
theorem quarter_le_half_squaredDistance {n : ℕ} (z : Fin n → ℤ) :
    (n : ℝ) / 4 ≤ squaredDistance (fun _ => 1 / 2) z := by
  have hfloor : nearestInt (1 / 2) = 1 := by
    unfold nearestInt
    rw [show (1 / 2 : ℝ) + 1 / 2 = (1 : ℤ) by norm_num, Int.floor_intCast]
  have hcenter : centered (1 / 2) ^ 2 = 1 / 4 := by
    norm_num [centered, hfloor]
  calc
    (n : ℝ) / 4 = ∑ _ : Fin n, (1 / 4 : ℝ) := by simp [div_eq_mul_inv]
    _ = ∑ _ : Fin n, centered (1 / 2) ^ 2 := by rw [hcenter]
    _ ≤ squaredDistance (fun _ => 1 / 2) z :=
      (least_squaredDistance (fun _ : Fin n => 1 / 2)).2 ⟨z, rfl⟩

/-- A translational cover by `ℤⁿ` has a point at squared distance at least
`n / 4` from any chosen center. The cover hypothesis expresses `x = y + z`. -/
theorem exists_quarter_le_squaredRadius_of_cover {n : ℕ} {K : Set (Fin n → ℝ)}
    (cover : ∀ x : Fin n → ℝ, ∃ y ∈ K, ∃ z : Fin n → ℤ,
      ∀ i, x i = y i + (z i : ℝ)) (c : Fin n → ℝ) :
    ∃ y ∈ K, (n : ℝ) / 4 ≤ ∑ i, (y i - c i) ^ 2 := by
  obtain ⟨y, hy, z, hxyz⟩ := cover (fun i => c i + 1 / 2)
  refine ⟨y, hy, (quarter_le_half_squaredDistance z).trans_eq ?_⟩
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro i _
  have hi : c i + 1 / 2 = y i + (z i : ℝ) := hxyz i
  rw [show (1 / 2 : ℝ) - (z i : ℝ) = y i - c i by linarith]

end IntegerLatticeTiles
