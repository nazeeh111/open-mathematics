import PolytopeGeometry
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith

noncomputable section
open Set

namespace PolytopeGeometry

/-- Splitting the pole segment at a point in the base makes the two solid
cones cover the entire hull. This works for arbitrary nonempty bases. -/
theorem hull_split_at_base {S : Set Space} (hne : S.Nonempty) {p q c : Space}
    (hc : c ∈ convexHull ℝ S) (hseg : c ∈ segment ℝ p q) :
    convexHull ℝ (insert p (insert q S)) =
      convexHull ℝ (insert p S) ∪ convexHull ℝ (insert q S) := by
  let U := convexHull ℝ (insert p S)
  let D := convexHull ℝ (insert q S)
  have hu : convexHull ℝ S ⊆ U := convexHull_mono (Set.subset_insert p S)
  have hd : convexHull ℝ S ⊆ D := convexHull_mono (Set.subset_insert q S)
  have hp : p ∈ U := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hq : q ∈ D := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hline : c ∈ range (AffineMap.lineMap p q : ℝ → Space) := by
    rw [segment_eq_image_lineMap] at hseg
    exact Set.image_subset_range _ _ hseg
  have poles : segment ℝ p q ⊆ U ∪ D := by
    rw [← insert_endpoints_openSegment]
    refine Set.insert_subset_iff.mpr ⟨Or.inl hp, Set.insert_subset_iff.mpr ⟨Or.inr hq, ?_⟩⟩
    intro z hz
    rcases openSegment_subset_union p q hline hz with h | h | h
    · exact Or.inl (h ▸ hu hc)
    · exact Or.inl ((convex_convexHull ℝ _).segment_subset hp (hu hc)
        (openSegment_subset_segment _ _ _ h))
    · exact Or.inr ((convex_convexHull ℝ _).segment_subset (hd hc) hq
        (openSegment_subset_segment _ _ _ h))
  apply Set.Subset.antisymm
  · rw [show insert p (insert q S) = ({p,q} : Set Space) ∪ S by ext; simp [or_assoc],
        convexHull_union (Set.insert_nonempty p {q}) hne, convexHull_pair]
    intro z hz
    obtain ⟨w, hw, b, hb, hz⟩ := mem_convexJoin.mp hz
    rcases poles hw with hw | hw
    · exact Or.inl ((convex_convexHull ℝ _).segment_subset hw (hu hb) hz)
    · exact Or.inr ((convex_convexHull ℝ _).segment_subset hw (hd hb) hz)
  · apply Set.union_subset
    · apply convexHull_mono
      intro x hx
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact convexHull_mono (Set.subset_insert p _)

/-- The slice shared by cones on opposite sides of the base plane is the
full base and contains no other points of either solid. -/
private theorem meets_base {S : Set Space} (hne : S.Nonempty) {p q : Space}
    (height : Space →ₗ[ℝ] ℝ) (level : ℝ) (hbase : ∀ x ∈ S, height x = level)
    (hp : level < height p) (hq : height q < level) :
    convexHull ℝ (insert p S) ∩ convexHull ℝ (insert q S) = convexHull ℝ S := by
  classical
  have flat : convexHull ℝ S ⊆ {x | height x = level} := by
    apply convexHull_min hbase
    exact convex_hyperplane height.isLinear level
  have below : convexHull ℝ (insert q S) ⊆ {x | height x ≤ level} := by
    apply convexHull_min _ (convex_halfSpace_le height.isLinear level)
    intro x hx
    rcases hx with h | h
    · simpa [h] using hq.le
    · exact (hbase x h).le
  apply Set.Subset.antisymm
  · rintro z ⟨hu, hd⟩
    have hz : height z ≤ level := below hd
    rw [convexHull_insert hne] at hu
    obtain ⟨a, ha, b, hb, α, β, hα, hβ, hs, he⟩ := mem_convexJoin.mp hu
    have : a = p := ha
    subst a
    have hb0 : height b = level := flat hb
    have hheight := congrArg height he
    simp only [map_add, map_smul, smul_eq_mul, hb0] at hheight
    have hzero : α = 0 := by
      by_contra h
      have hpos := mul_pos (lt_of_le_of_ne hα (Ne.symm h)) (sub_pos.mpr hp)
      nlinarith [congrArg (fun t : ℝ => t * level) hs]
    have hone : β = 1 := by linarith
    have heq : b = z := by simpa [hzero, hone] using he
    exact heq ▸ hb
  · exact Set.subset_inter
      (convexHull_mono (Set.subset_insert p S))
      (convexHull_mono (Set.subset_insert q S))

/-- A two-cell Hamiltonian mesh for a real triangular bipyramid. The
separating plane may be affine, and the pole segment need not be normal to it.
The two full-span conditions express nonzero tetrahedron volumes. -/
theorem triangular_bipyramid (base : Finset Space) (p q : Space)
    (three : base.card = 3)
    (full_p : affineSpan ℝ (insert p (base : Set Space)) = ⊤)
    (full_q : affineSpan ℝ (insert q (base : Set Space)) = ⊤)
    (height : Space →ₗ[ℝ] ℝ) (level : ℝ)
    (on_plane : ∀ x ∈ base, height x = level)
    (above : level < height p) (below : height q < level)
    (crossing : ∃ c ∈ segment ℝ p q, c ∈ convexHull ℝ (base : Set Space)) :
    HamiltonianMesh (insert p (insert q base))
      (fun i : Fin 2 => if i = 0 then insert p base else insert q base) := by
  classical
  have hp : p ∉ base := fun h => (ne_of_gt above) (on_plane p h)
  have hq : q ∉ base := fun h => (ne_of_lt below) (on_plane q h)
  have hpq : p ≠ q := by rintro rfl; linarith
  have hdiff : insert p base ≠ insert q base := by
    intro eq
    have h : p ∈ insert q base := eq ▸ Finset.mem_insert_self p base
    exact (Finset.mem_insert.mp h).elim hpq hp
  have base_sub : base ⊆ insert p (insert q base) :=
    (Finset.subset_insert q base).trans (Finset.subset_insert p _)
  have common : insert p base ∩ insert q base = base := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    aesop
  have nonempty : (base : Set Space).Nonempty := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < base.card by omega)
    exact ⟨x,hx⟩
  obtain ⟨c, hcseg, hcbase⟩ := crossing
  have cover := hull_split_at_base nonempty hcbase hcseg
  have face := meets_base nonempty height level on_plane above below
  have common_s : insert p (base : Set Space) ∩ insert q (base : Set Space) = base := by
    simpa using (congrArg (fun t : Finset Space => (t : Set Space)) common)
  constructor
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hdiff, Ne.symm hdiff]
  · intro i
    fin_cases i <;> simp [hp, hq, three, full_p, full_q, Finset.insert_subset_iff, base_sub]
  · ext z
    simp [Fin.exists_fin_two, Finset.coe_insert, cover]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [face, common_s, Set.inter_comm (insert q _),
      Set.inter_comm (convexHull ℝ (insert q (base : Set Space)))]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    change ((insert p base).filter (· ∈ insert q base)).card = 3
    rw [Finset.filter_mem_eq_inter, common, three]

#print axioms triangular_bipyramid
end PolytopeGeometry
