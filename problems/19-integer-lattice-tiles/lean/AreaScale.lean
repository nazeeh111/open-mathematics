import Target
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
The same conversion factor applies on every Euclidean hyperplane in a
fixed dimension. The quotient by this factor agrees with ordinary
Euclidean volume on a flat isometric copy of the model space.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace IntegerLatticeTiles

noncomputable section

private abbrev model (k : ℕ) := EuclideanSpace ℝ (Fin k)

private def scaleNN (k : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor
    (Measure.hausdorffMeasure (Module.finrank ℝ (model k)) : Measure (model k)) volume

def areaScale (k : ℕ) : ℝ := scaleNN k

theorem areaScale_pos (k : ℕ) : 0 < areaScale k := by
  change 0 < ((scaleNN k : ℝ≥0) : ℝ)
  exact NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (Measure.hausdorffMeasure (Module.finrank ℝ (model k)) : Measure (model k)) volume)

theorem hausdorff_flat (k : ℕ) (s : Set (EuclideanSpace ℝ (Fin k))) :
    Measure.hausdorffMeasure (k : ℝ) s = ENNReal.ofReal (areaScale k) * volume s := by
  have eq : (Measure.hausdorffMeasure (Module.finrank ℝ (model k)) : Measure (model k)) =
      scaleNN k • (volume : Measure (model k)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have finrank : Module.finrank ℝ (model k) = k := by simp [model]
  rw [finrank] at eq
  rw [eq,Measure.smul_apply,areaScale,ENNReal.ofReal_coe_nnreal]
  rfl

theorem hausdorff_isometric {k n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hf : Isometry f)
    (s : Set (EuclideanSpace ℝ (Fin k))) :
    Measure.hausdorffMeasure (k : ℝ) (f '' s) = ENNReal.ofReal (areaScale k) * volume s := by
  rw [hf.hausdorffMeasure_image (Or.inl (by positivity)),hausdorff_flat]

def normalizedArea {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  surfaceArea K / areaScale (n - 1)

theorem normalizedArea_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ normalizedArea K := div_nonneg ENNReal.toReal_nonneg (areaScale_pos _).le

theorem normalizedArea_ratio {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) :
    normalizedArea K / normalizedArea L = surfaceArea K / surfaceArea L := by
  unfold normalizedArea
  rw [div_div_div_cancel_right₀ (areaScale_pos _).ne']

end

#print axioms areaScale_pos
#print axioms hausdorff_isometric
#print axioms normalizedArea_ratio

end IntegerLatticeTiles
