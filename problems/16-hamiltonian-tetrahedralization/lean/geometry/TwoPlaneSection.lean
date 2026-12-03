import PolytopeGeometry
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace PolytopeGeometry

/-- The section of the hull of two point sets by a plane containing the first
set. The second set can meet both open halfspaces. -/
theorem plane_section_hull_union {A B : Set Space} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : Space →ₗ[ℝ] ℝ) (level : ℝ) (flat : ∀ a ∈ A, h a = level) :
    convexHull ℝ (A ∪ B) ∩ {z | h z = level} =
      convexHull ℝ (A ∪ (convexHull ℝ B ∩ {z | h z = level})) := by
  let U := convexHull ℝ (A ∪ (convexHull ℝ B ∩ {z | h z = level}))
  have hA : convexHull ℝ A ⊆ U := convexHull_mono Set.subset_union_left
  have planeA : convexHull ℝ A ⊆ {z | h z = level} :=
    convexHull_min flat (convex_hyperplane h.isLinear level)
  apply Subset.antisymm
  · rintro z ⟨hz, hzflat⟩
    rw [convexHull_union ha hb] at hz
    obtain ⟨a, hA', b, hB', α, β, hα, hβ, hsum, heq⟩ := mem_convexJoin.mp hz
    by_cases zero : β = 0
    · have one : α = 1 := by linarith
      have az : a = z := by simpa [zero, one] using heq
      exact az ▸ hA hA'
    · have hbflat : h b = level := by
        have az : h a = level := planeA hA'
        have zz : h z = level := hzflat
        have hv := congrArg h heq
        simp only [map_add, map_smul, smul_eq_mul, az, zz] at hv
        have product_zero : β * (h b - level) = 0 := by
          nlinarith [congrArg (fun t : ℝ => t * level) hsum]
        exact sub_eq_zero.mp ((mul_eq_zero.mp product_zero).resolve_left zero)
      have bU : b ∈ U := subset_convexHull ℝ _ (Or.inr ⟨hB', hbflat⟩)
      exact (convex_convexHull ℝ _).segment_subset (hA hA') bU
          ⟨α, β, hα, hβ, hsum, heq⟩
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_hyperplane h.isLinear level))
    rintro x (hx | ⟨hx, hp⟩)
    · exact ⟨subset_convexHull ℝ _ (Or.inl hx), flat x hx⟩
    · exact ⟨convexHull_mono Set.subset_union_right hx, hp⟩

/-- If the other polygon's intersection with this plane is contained in
the first polygon, the section of their full hull is just the first polygon. -/
theorem plane_section_eq_base {A B : Set Space} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : Space →ₗ[ℝ] ℝ) (level : ℝ) (flat : ∀ a ∈ A, h a = level)
    (inside : convexHull ℝ B ∩ {z | h z = level} ⊆ convexHull ℝ A) :
    convexHull ℝ (A ∪ B) ∩ {z | h z = level} = convexHull ℝ A := by
  rw [plane_section_hull_union ha hb h level flat]
  exact Subset.antisymm
    (convexHull_min (Set.union_subset (subset_convexHull ℝ A) inside) (convex_convexHull ℝ A))
    (convexHull_mono Set.subset_union_left)

#print axioms plane_section_hull_union
#print axioms plane_section_eq_base
end PolytopeGeometry
