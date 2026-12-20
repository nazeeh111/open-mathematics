import PolytopeGeometry
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith

noncomputable section
open Set

namespace PolytopeGeometry

/-- A vertex triangulation of the base in a specified affine plane, with
its nondegenerate triangles in edge-adjacent traversal order. -/
structure PlanarTrianglePath (S : Finset Space) {n : ℕ} (t : Fin n → Finset Space)
    (height : Space →ₗ[ℝ] ℝ) (level : ℝ) : Prop where
  nonempty : 0 < n
  distinct : Function.Injective t
  on_plane : ∀ x ∈ S, height x = level
  triangles : ∀ i, (t i).card = 3 ∧ t i ⊆ S ∧
    {x | height x = level} ⊆ (affineSpan ℝ (t i : Set Space) : Set Space)
  covers : (⋃ i, convexHull ℝ (t i : Set Space)) = convexHull ℝ (S : Set Space)
  meets : ∀ i j, convexHull ℝ (t i : Set Space) ∩ convexHull ℝ (t j : Set Space) =
    convexHull ℝ ((t i : Set Space) ∩ (t j : Set Space))
  follows : ∀ i j, i.val + 1 = j.val → (t i ∩ t j).card = 2

/-- A plane and one point off it span all real three-space. -/
theorem cone_span {T : Set Space} {p : Space}
    (height : Space →ₗ[ℝ] ℝ) (level : ℝ) (off : height p ≠ level)
    (nonempty : T.Nonempty) (on_plane : ∀ a ∈ T, height a = level)
    (spans : {x | height x = level} ⊆ (affineSpan ℝ T : Set Space)) :
    affineSpan ℝ (insert p T) = ⊤ := by
  obtain ⟨b, hb⟩ := nonempty
  let L := affineSpan ℝ (insert p T)
  have hp : p ∈ L := subset_affineSpan ℝ _ (Set.mem_insert _ _)
  have hbL : b ∈ L := subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ hb)
  refine eq_top_iff.mpr ?_
  intro x _
  let a := (height x - level) / (height p - level)
  let y := x - a • (p - b)
  have hy : height y = level := by
    dsimp [y, a]
    rw [map_sub, map_smul, map_sub, on_plane b hb, smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr off)]
    ring
  have hylevel := spans (show y ∈ {z | height z = level} from hy)
  have hyL : y ∈ L := (affineSpan_mono ℝ (Set.subset_insert p T)) hylevel
  have h := L.smul_vsub_vadd_mem a hp hbL hyL
  change a • (p - b) + (x - a • (p - b)) ∈ L at h
  simpa [add_comm] using h

/-- Two representations on segments from the apex to the base have the same
height parameter, and off the apex they have the same base point. -/
private theorem cone_intersection {T U : Set Space} {p : Space}
    (height : Space →ₗ[ℝ] ℝ) (level : ℝ) (off : height p ≠ level)
    (hT : T.Nonempty) (hU : U.Nonempty)
    (ht : ∀ a ∈ T, height a = level) (hu : ∀ a ∈ U, height a = level)
    (meet : convexHull ℝ T ∩ convexHull ℝ U = convexHull ℝ (T ∩ U)) :
    convexHull ℝ (insert p T) ∩ convexHull ℝ (insert p U) =
      convexHull ℝ (insert p (T ∩ U)) := by
  classical
  have baseT := convexHull_min ht (convex_hyperplane height.isLinear level)
  have baseU := convexHull_min hu (convex_hyperplane height.isLinear level)
  apply Set.Subset.antisymm
  · rintro z ⟨hzT,hzU⟩
    rw [convexHull_insert hT] at hzT
    rw [convexHull_insert hU] at hzU
    obtain ⟨p₁, hp₁, b, hb, a, d, ha, hd, had, ez⟩ := mem_convexJoin.mp hzT
    obtain ⟨p₂, hp₂, c, hc, a', d', ha', hd', had', ez'⟩ := mem_convexJoin.mp hzU
    have : p₁ = p := hp₁
    subst p₁
    have : p₂ = p := hp₂
    subst p₂
    have hb0 : height b = level := baseT hb
    have hc0 : height c = level := baseU hc
    have hh := congrArg height (ez.trans ez'.symm)
    simp only [map_add, map_smul, smul_eq_mul, hb0, hc0] at hh
    have zero : (a - a') * (height p - level) = 0 := by
      nlinarith [congrArg (fun r : ℝ => r * level) had,
                 congrArg (fun r : ℝ => r * level) had']
    have ea : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr off))
    have ed : d = d' := by linarith
    subst a'
    subst d'
    have hp : p ∈ convexHull ℝ (insert p (T ∩ U)) := subset_convexHull ℝ _ (Set.mem_insert _ _)
    by_cases dz : d = 0
    · have ao : a = 1 := by linarith
      have h : p = z := by simpa [dz, ao] using ez
      exact h ▸ hp
    · have same : b = c := smul_right_injective Space dz (add_left_cancel (ez.trans ez'.symm))
      have hbBoth : b ∈ convexHull ℝ (T ∩ U) := meet ▸ (show b ∈ convexHull ℝ T ∩ convexHull ℝ U from
        ⟨hb, same.symm ▸ hc⟩)
      have hbCone := convexHull_mono (Set.subset_insert p (T ∩ U)) hbBoth
      exact (convex_convexHull ℝ _).segment_subset hp hbCone ⟨a, d, ha, hd, had, ez⟩
  · exact Set.subset_inter (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
      (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right))

/-- Cone every triangle of the ordered planar mesh to a point at a different
height. The resulting nondegenerate tetrahedra satisfy the exact solid-mesh interface. -/
theorem cone_planar_path {S : Finset Space} {n : ℕ} {t : Fin n → Finset Space}
    {height : Space →ₗ[ℝ] ℝ} {level : ℝ} (base : PlanarTrianglePath S t height level)
    (p : Space) (off : height p ≠ level) :
    HamiltonianMesh (insert p S) (fun i => insert p (t i)) := by
  classical
  have nin (i : Fin n) : p ∉ t i := fun h => off (base.on_plane p ((base.triangles i).2.1 h))
  have nonempty (i : Fin n) : (t i : Set Space).Nonempty := by
    have card := (base.triangles i).1
    exact Finset.card_pos.mp (show 0 < (t i).card by omega)
  have nonemptyS : (S : Set Space).Nonempty :=
    (nonempty ⟨0, base.nonempty⟩).mono (base.triangles _).2.1
  have on (i : Fin n) : ∀ a ∈ (t i : Set Space), height a = level :=
    fun a h => base.on_plane a ((base.triangles i).2.1 h)
  have common (i j : Fin n) : insert p (t i) ∩ insert p (t j) = insert p (t i ∩ t j) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    tauto
  constructor
  · exact base.nonempty
  · intro i j eq
    apply base.distinct
    simpa [nin] using congrArg (fun s : Finset Space => s.erase p) eq
  · intro i
    refine ⟨by simp [nin, (base.triangles i).1], Finset.insert_subset_insert _ (base.triangles i).2.1, ?_⟩
    rw [Finset.coe_insert]
    exact cone_span height level off (nonempty i) (on i) (base.triangles i).2.2
  · simp only [Finset.coe_insert]
    calc
      _ = ⋃ i, convexJoin ℝ {p} (convexHull ℝ (t i : Set Space)) := by
        apply iUnion_congr
        exact fun i => convexHull_insert (nonempty i)
      _ = _ := by rw [← convexJoin_iUnion_right, base.covers, convexHull_insert nonemptyS]
  · intro i j
    have eq := congrArg (fun s : Finset Space => (s : Set Space)) (common i j)
    simp only [Finset.coe_inter, Finset.coe_insert] at eq ⊢
    rw [eq]
    exact cone_intersection height level off (nonempty i) (nonempty j) (on i) (on j) (base.meets i j)
  · intro i j hij
    change ((insert p (t i)).filter (· ∈ insert p (t j))).card = 3
    rw [Finset.filter_mem_eq_inter, common]
    simp [nin, base.follows i j hij]

#print axioms cone_span
#print axioms cone_planar_path
end PolytopeGeometry
