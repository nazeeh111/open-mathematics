import MarkedFlipMixed

/-!
The seven sites of the mixed example are all extreme. The support
through b,c,s,t is common to the last pair of old base triangles.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed

def score (i j k : ℝ) : Space →ₗ[ℝ] ℝ where
  toFun x := i*x 0 + j*x 1 + k*x 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem score_eval (i j k x y z : ℝ) : score i j k ![x,y,z] = i*x+j*y+k*z := rfl

private theorem exposed (v : Space) (L : Space →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ region, x = v ∨ L x < L v) :
    v ∉ convexHull ℝ ((region : Set Space) \ {v}) := by
  have sep : (region : Set Space) \ {v} ⊆ {x | L x < L v} := by
    rintro x ⟨hx,ne⟩
    exact (h x hx).resolve_left ne
  exact fun hv => (lt_irrefl (L v)) (convexHull_min sep (convex_halfSpace_lt L.isLinear (L v)) hv)

theorem on_region {q : Space → Prop} (h : q a ∧ q r ∧ q s ∧ q t ∧ q p ∧ q b ∧ q c) :
    ∀ x ∈ region, q x := by
  intro x hx
  simp only [region, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2

/-- Individual strict supports make the listed points indispensable. -/
theorem vertices_real : IsVertexSet region := by
  constructor
  · apply eq_top_iff.mpr
    rw [← spans r]
    apply affineSpan_mono
    rw [← points_range, ← FiveSite.coe_vertices]
    exact sub_right
  · apply on_region
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · apply exposed _ (score 1 (-1) 0)
      apply on_region
      refine ⟨.inl rfl,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score 0 0 (-1))
      apply on_region
      refine ⟨.inr ?_,.inl rfl,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score 0 0 1)
      apply on_region
      refine ⟨.inr ?_,.inr ?_,.inl rfl,.inr ?_,.inr ?_,.inr ?_,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score (-1) 1 0)
      apply on_region
      refine ⟨.inr ?_,.inr ?_,.inr ?_,.inl rfl,.inr ?_,.inr ?_,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score (-1) (-1) (-1))
      apply on_region
      refine ⟨.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl rfl,.inr ?_,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score (-1) 2 0)
      apply on_region
      refine ⟨.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl rfl,.inr ?_⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]
    · apply exposed _ (score 4 0 5)
      apply on_region
      refine ⟨.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl rfl⟩ <;> norm_num [p,a,b,c,r,s,t,score_eval]

theorem seven : region.card = 7 := by
  let v : Fin 7 → Space := ![a,r,s,t,p,b,c]
  have eq : Finset.univ.image v = region := by
    rw [show (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide]
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  have upper : region.card ≤ 7 := by
    rw [← eq]
    exact Finset.card_image_le.trans (by simp)
  have lower : (region.image (score 1 2 3)).card = 7 := by
    norm_num [region,p,a,b,c,r,s,t,score_eval]
  apply le_antisymm upper
  rw [← lower]
  exact Finset.card_image_le

def UpperSupport (X : Finset Space) : Prop :=
  ∃ L : Space →ₗ[ℝ] ℝ, L p < 1 ∧ (∀ u ∈ X, u ≠ p → L u = 1) ∧
    ∀ u ∈ region, L u ≤ 1

theorem support_right (i : Fin 2) : UpperSupport (original right i) := by
  fin_cases i
  · change UpperSupport {p,a,b,c}
    refine ⟨score 1 1 1,?_⟩
    norm_num [region,p,a,b,c,r,s,t,score_eval]
  · change UpperSupport {p,a,b,r}
    refine ⟨score 1 1 (2/3),?_⟩
    norm_num [region,p,a,b,c,r,s,t,score_eval]

theorem support_left (i : Fin 2) : UpperSupport (original left i) := by
  fin_cases i
  · change UpperSupport {p,b,s,c}
    refine ⟨score (7/8) 1 1,?_⟩
    norm_num [region,p,a,b,c,r,s,t,score_eval]
  · change UpperSupport {p,b,s,t}
    refine ⟨score (7/8) 1 1,?_⟩
    norm_num [region,p,a,b,c,r,s,t,score_eval]

#print axioms vertices_real
#print axioms seven
#print axioms support_right
#print axioms support_left

end PolytopeGeometry.MarkedFlip.Check.Mixed
