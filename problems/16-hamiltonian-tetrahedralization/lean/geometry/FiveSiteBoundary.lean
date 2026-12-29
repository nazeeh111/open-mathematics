import FiveSite

/-!
An interior point of the common triangle can be approached from
every direction through the five-point hull. This fact rules out
a third full tetrahedron glued along the common triangle.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.FiveSite

variable {P : Points} {w u : Mass}

/-- For a spanning configuration, represent x with total mass one and
nonnegative coordinates at the negative sites of the relation. -/
theorem Relation.directed (r : Relation P w) (neg : ∃ i, w i < 0) (x : Space) :
    ∃ v : Mass, (∑ i, v i = 1) ∧ (∑ i, v i • P i = x) ∧ ∀ i, w i < 0 → 0 ≤ v i := by
  have mem : x ∈ affineSpan ℝ (range P) := by rw [r.full]; trivial
  obtain ⟨a, one, eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype mem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ one] at eq
  let s := Finset.univ.filter (fun i => w i < 0)
  obtain ⟨k,hk⟩ := neg
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨j, _, hmax⟩ := s.exists_max_image (fun i => a i / w i) hs
  let t := a j / w j
  refine ⟨fun i => a i - t * w i, ?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, one, r.total, mul_zero, sub_zero]
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← eq,
      r.balance, smul_zero, sub_zero]
  · intro i hi
    exact sub_nonneg.mpr ((div_le_iff_of_neg hi).mp
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))

/-- Adding mass only on S brings any point x into the hull. More
precisely, the segment from x to a point of conv(S) hits the hull
with strictly positive weight on x. -/
theorem Relation.approach (r : Relation P w) (pos : ∃ i, 0 ≤ w i) (neg : ∃ i, w i < 0)
    {S : Set Space} (base : ∀ i, 0 ≤ w i → P i ∈ S) (x : Space) :
    ∃ z ∈ convexHull ℝ S, ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a • x + b • z ∈ convexHull ℝ (range P) := by
  obtain ⟨v, total, point, nonneg⟩ := r.directed neg x
  let u : Mass := fun i => if 0 ≤ w i then 1 + |v i| else 0
  let M := ∑ i, u i
  have nn (i : Site) : 0 ≤ u i := by
    dsimp [u]
    split
    · exact add_nonneg zero_le_one (abs_nonneg _)
    · exact le_rfl
  have hM : 0 < M := by
    obtain ⟨i, hi⟩ := pos
    apply Finset.sum_pos' (fun j _ => nn j)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [u, if_pos hi]
    exact add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let z := M⁻¹ • ∑ i, u i • P i
  have hz : Weights P z (fun i => M⁻¹ * u i) := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hM.le) (nn i), ?_, ?_⟩
    · rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hM.ne'
    · simp only [z, mul_smul, Finset.smul_sum]
  have inS : z ∈ convexHull ℝ S := by
    refine hz.mem ?_
    intro i hi
    simp only [u, if_neg (fun h => hi (base i h)), mul_zero]
  let a := (1 + M)⁻¹
  have hm : 0 < 1 + M := add_pos zero_lt_one hM
  have ha : 0 < a := inv_pos.mpr hm
  have sum : a + a * M = 1 := by
    calc
      _ = a * (1 + M) := by ring
      _ = _ := inv_mul_cancel₀ hm.ne'
  refine ⟨z, inS, a, a*M, ha, (mul_pos ha hM).le, sum, ?_⟩
  have hy : Weights P (a • x + (a * M) • z) (fun i => a * (v i + u i)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      apply mul_nonneg ha.le
      dsimp [u]
      split
      · linarith only [neg_le_abs (v i)]
      · rename_i hn
        rw [add_zero]
        exact nonneg i (lt_of_not_ge hn)
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, total]
      exact inv_mul_cancel₀ hm.ne'
    · have unscale : M • z = ∑ i, u i • P i := by
        rw [show z = M⁻¹ • ∑ i, u i • P i from rfl, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
      simp only [mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, point, unscale, smul_add]
  exact hy.mem (fun i h => (h (Set.mem_range_self i)).elim)

/-- If an entire convex set touches the hull only along the base, then
it lies in the affine span of the base. This is the no-third-cell step. -/
theorem Relation.pinned (r : Relation P w) (pos : ∃ i, 0 ≤ w i) (neg : ∃ i, w i < 0)
    {S X : Set Space} (base : ∀ i, 0 ≤ w i → P i ∈ S) (included : S ⊆ X)
    (touch : convexHull ℝ X ∩ convexHull ℝ (range P) ⊆ convexHull ℝ S) :
    X ⊆ (affineSpan ℝ S : Set Space) := by
  intro x hx
  obtain ⟨z,hz,a,b,ha,hb,one,hy⟩ := r.approach pos neg base x
  let y := a • x + b • z
  have inX : y ∈ convexHull ℝ X :=
    (convex_convexHull ℝ X) (subset_convexHull ℝ X hx) (convexHull_mono included hz) ha.le hb one
  have inS : y ∈ convexHull ℝ S := touch ⟨inX,hy⟩
  let L := affineSpan ℝ S
  have zL : z ∈ L := convexHull_subset_affineSpan S hz
  have yL : y ∈ L := convexHull_subset_affineSpan S inS
  have e : y - z = a • (x - z) := by
    funext i
    simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show b = 1-a by linarith only [one]]
    ring
  have h := L.smul_vsub_vadd_mem a⁻¹ yL zL zL
  change a⁻¹ • (y - z) + z ∈ L at h
  rwa [e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, sub_add_cancel] at h

theorem tetra_independent {X : Finset Space} (four : X.card = 4)
    (full : affineSpan ℝ (X : Set Space) = ⊤) :
    AffineIndependent ℝ ((↑) : X → Space) := by
  rw [← @Subtype.range_coe _ (X : Set Space)] at full
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := 3)
    (by simp [four]), ← direction_affineSpan]
  erw [full, AffineSubspace.direction_top, finrank_top]
  simp [Space]

end PolytopeGeometry.FiveSite
