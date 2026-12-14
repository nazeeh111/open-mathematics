import Mathlib.Analysis.Convex.Cone.Extension

/-! A convenient form of the Riesz extension theorem on an image. -/

namespace Prophet58.Threshold
noncomputable section

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem extend_image (A : X →ₗ[ℝ] Y) (v : X →ₗ[ℝ] ℝ) (cone : ConvexCone ℝ Y)
    (hz : (0:Y) ∈ cone)
    (hp : ∀ x, A x ∈ cone → 0 ≤ v x)
    (hd : ∀ y, ∃ x, A x + y ∈ cone) :
    ∃ L : Y →ₗ[ℝ] ℝ, (∀ x, L (A x) = v x) ∧ ∀ y ∈ cone, 0 ≤ L y := by
  have he : ∀ x y, A x = A y → v x = v y := by
    intro x y h
    apply le_antisymm
    · have b := hp (y-x) (by rw [map_sub,h,sub_self]; exact hz)
      rwa [map_sub,sub_nonneg] at b
    · have b := hp (x-y) (by rw [map_sub,h,sub_self]; exact hz)
      rwa [map_sub,sub_nonneg] at b
  have pre : ∀ z : LinearMap.range A, ∃ x, A x = z.val := fun z => z.property
  choose f hf using pre
  let u : LinearMap.range A →ₗ[ℝ] ℝ := {
    toFun := fun z => v (f z)
    map_add' := by
      intro a b
      change v (f (a+b)) = v (f a)+v (f b)
      rw [← map_add]
      apply he
      rw [hf,map_add,hf,hf]
      rfl
    map_smul' := by
      intro c z
      change v (f (c • z)) = c • v (f z)
      rw [← map_smul]
      apply he
      rw [hf,map_smul,hf]
      rfl }
  obtain ⟨L,hL,H⟩ := riesz_extension cone ⟨LinearMap.range A,u⟩
    (fun z h => hp (f z) (by rw [hf]; exact h)) (fun y => by
      obtain ⟨x,h⟩ := hd y
      exact ⟨⟨A x,x,rfl⟩,h⟩)
  refine ⟨L,?_,H⟩
  intro x
  let z : LinearMap.range A := ⟨A x,x,rfl⟩
  exact (hL z).trans (he (f z) x (hf z))

end
end Prophet58.Threshold
