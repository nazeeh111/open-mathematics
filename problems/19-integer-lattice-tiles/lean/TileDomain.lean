import Target
import GaussianFactorization
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Pass from actual compact convex tiles in Euclidean space to fundamental
domains for the coordinate action. The tiles may overlap on their
boundaries, so disjointness of interiors must be used only almost everywhere.
-/

open MeasureTheory Set Filter
open scoped Pointwise ENNReal

namespace IntegerLatticeTiles

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

noncomputable def coordinates (K : Set (EuclideanSpace ℝ (Fin n))) : Set (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ) '' K

theorem coordinates_compact (h : IsIntegerTile K) : IsCompact (coordinates K) :=
  h.2.1.image (EuclideanSpace.equiv (Fin n) ℝ).continuous

theorem coordinates_convex (h : IsIntegerTile K) : Convex ℝ (coordinates K) :=
  h.1.linear_image (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

theorem coordinates_translate (K : Set (EuclideanSpace ℝ (Fin n))) (z : Fin n → ℤ) :
    z +ᵥ coordinates K = coordinates (integerTranslate K z) := by
  change (fun x => integerCoordinates n z + x) '' ((EuclideanSpace.equiv (Fin n) ℝ) '' K) =
    (EuclideanSpace.equiv (Fin n) ℝ) '' (integerTranslate K z)
  unfold integerTranslate
  rw [Set.image_image, Set.image_image]
  apply congrArg (fun f => f '' K)
  funext x
  ext i
  change (z i : ℝ) + x i = x i + (z i : ℝ)
  exact add_comm _ _

theorem interior_coordinates (K : Set (EuclideanSpace ℝ (Fin n))) :
    interior (coordinates K) = coordinates (interior K) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.image_interior K).symm

theorem translated_interiors_disjoint (h : IsIntegerTile K) :
    Pairwise fun z w : Fin n → ℤ =>
      Disjoint (interior (z +ᵥ coordinates K)) (interior (w +ᵥ coordinates K)) := by
  intro z w ne
  rw [coordinates_translate, coordinates_translate, interior_coordinates, interior_coordinates]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  have eq := (EuclideanSpace.equiv (Fin n) ℝ).injective he
  subst b
  exact Set.disjoint_left.mp (h.2.2.2.1 ne) ha hb

theorem tile_fundamentalDomain (h : IsIntegerTile K) :
    IsAddFundamentalDomain (Fin n → ℤ) (coordinates K) volume := by
  refine ⟨(coordinates_compact h).measurableSet.nullMeasurableSet, ?_, ?_⟩
  · apply Eventually.of_forall
    intro x
    let f := EuclideanSpace.equiv (Fin n) ℝ
    have hx : f.symm x ∈ ⋃ z : Fin n → ℤ, integerTranslate K z := by
      rw [h.2.2.2.2]
      exact Set.mem_univ _
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    have ha : x ∈ z +ᵥ coordinates K := by
      rw [coordinates_translate]
      exact ⟨f.symm x, hz, f.apply_symm_apply _⟩
    exact ⟨-z, Set.mem_vadd_set_iff_neg_vadd_mem.mp ha⟩
  · intro z w ne
    have null (u : Fin n → ℤ) : volume (frontier (u +ᵥ coordinates K)) = 0 := by
      have hc : Convex ℝ (u +ᵥ coordinates K) :=
        (coordinates_convex h).translate (integerCoordinates n u)
      exact hc.addHaar_frontier volume
    refine measure_mono_null ?_ (measure_union_null (null z) (null w))
    rintro x ⟨hx, hy⟩
    by_cases hz : x ∈ interior (z +ᵥ coordinates K)
    · exact Or.inr ⟨subset_closure hy, fun hw =>
        Set.disjoint_left.mp (translated_interiors_disjoint h ne) hz hw⟩
    · exact Or.inl ⟨subset_closure hx, hz⟩

theorem centeredCube_volume (n : ℕ) : volume (centeredCube n) = 1 := by
  unfold centeredCube
  rw [Real.volume_pi_Ico (a := fun _ : Fin n => -(1 / 2)) (b := fun _ => 1 / 2)]
  norm_num

theorem tile_coordinate_volume (h : IsIntegerTile K) : volume (coordinates K) = 1 :=
  ((tile_fundamentalDomain h).measure_eq
    (centeredCube_isAddFundamentalDomain n volume)).trans (centeredCube_volume n)

theorem tile_volume (h : IsIntegerTile K) : volume K = 1 := by
  let f := EuclideanSpace.measurableEquiv (Fin n)
  have hp : MeasurePreserving f := EuclideanSpace.volume_preserving_measurableEquiv _
  have he : f ⁻¹' coordinates K = K := Set.preimage_image_eq _ f.injective
  have hm := (coordinates_compact h).measurableSet
  calc
    volume K = volume (f ⁻¹' coordinates K) := congrArg volume he.symm
    _ = volume (coordinates K) := hp.measure_preimage hm.nullMeasurableSet
    _ = 1 := tile_coordinate_volume h

/-- The translated Gaussian estimate needs no extra hypotheses about the
tile, its boundary or its volume. The scalar a is the density factor per
coordinate. -/
theorem tile_gaussian_mass {β a : ℝ} (h : IsIntegerTile K) (hβ : 0 < β) (ha : 0 ≤ a)
    (m : Fin n → ℝ) :
    (∫ x in coordinates K, a ^ n * gaussianKernel β (x - m)) ≤
      (∫ z in Set.Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))) ^ n :=
  gaussian_mass_le_interval_pow hβ ha (tile_fundamentalDomain h)
    (coordinates_compact h).measurableSet (by rw [tile_coordinate_volume h]; exact ENNReal.one_ne_top) m

theorem tile_gaussian_mass_euclidean {β a : ℝ} (h : IsIntegerTile K)
    (hβ : 0 < β) (ha : 0 ≤ a) (m : EuclideanSpace ℝ (Fin n)) :
    (∫ x in K, a ^ n * Real.exp (-(∑ i, (x i - m i) ^ 2) / (2 * β))) ≤
      (∫ z in Set.Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))) ^ n := by
  let f := EuclideanSpace.measurableEquiv (Fin n)
  have hp : MeasurePreserving f := EuclideanSpace.volume_preserving_measurableEquiv _
  have eq := hp.setIntegral_image_emb f.measurableEmbedding
    (fun y => a ^ n * gaussianKernel β (y - f m)) K
  exact eq.symm.trans_le (tile_gaussian_mass h hβ ha (f m))

#print axioms tile_volume
#print axioms tile_gaussian_mass_euclidean
#print axioms tile_fundamentalDomain
#print axioms tile_coordinate_volume
#print axioms tile_gaussian_mass

end IntegerLatticeTiles
