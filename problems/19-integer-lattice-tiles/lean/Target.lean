import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Data.Real.Sqrt

/-! Novaga–Song, arXiv:2611.34898, Question 16 of v1 and Question 15 of v2. -/

open Filter MeasureTheory
open scoped Topology

namespace IntegerLatticeTiles

/-- Translate `K` by the integer vector `z`, cast coordinatewise into Euclidean space. -/
def integerTranslate {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  let shift := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (z i : ℝ))
  (fun x => x + shift) '' K

/-- A convex body whose integer translates tile Euclidean space. -/
def IsIntegerTile {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    (Pairwise fun z w => Disjoint (interior (integerTranslate K z))
      (interior (integerTranslate K w))) ∧
    (⋃ z : Fin n → ℤ, integerTranslate K z) = Set.univ

/-- The dimension-dependent normalization of Hausdorff measure cancels in the ratio. -/
noncomputable def surfaceArea {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Measure.hausdorffMeasure (n - 1 : ℕ) (frontier K)).toReal

/-- The declaration name follows v1. In v2 this is Question 15.
Indexing by `n + 1` uses every positive dimension. The radius in each dimension gives a
centered Euclidean ball of the same Lebesgue volume as the tile. -/
def NovagaSongQuestion16 : Prop :=
  ∃ (K : (n : ℕ) → Set (EuclideanSpace ℝ (Fin (n + 1)))) (radius : ℕ → ℝ),
    (∀ n, IsIntegerTile (K n) ∧ 0 < radius n ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (radius n)) =
        volume (K n)) ∧
    Tendsto (fun n => surfaceArea (K n) /
      surfaceArea (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (radius n)))
      atTop (𝓝 (Real.sqrt 2))

end IntegerLatticeTiles
