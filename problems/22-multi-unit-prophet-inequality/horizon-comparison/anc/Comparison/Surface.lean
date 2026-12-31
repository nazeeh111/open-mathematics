import Comparison.Interpolation

/-! For a fixed tangent line allow both child positions to vary. The
pass displacement is multiplied by the number of passes. The selection
displacement is multiplied by the number of selections. The set of
valid data is a convex cone in these five coordinates. -/
namespace Prophet58.Support
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 3000

def Sides (K M μ : ℝ) (j : ℕ) (U V : ℝ → ℝ) (q u v A s : ℝ) : Prop :=
  ∀ l : ℝ, 0 ≤ l →
    M*(U (q+u) - (A+u*s)) + l*K*(V (q-v) - (A-v*s)) ≤ μ*l^(j+1)

variable {K K₀ K₁ M M₀ M₁ μ μ₀ μ₁ t q u u₀ u₁ v v₀ v₁ A s z : ℝ}
  {U V : ℝ → ℝ} {j : ℕ}

theorem Sides.mix (a : Supported U) (b : Supported V)
    (k₀ : 0 ≤ K₀) (k₁ : 0 ≤ K₁) (m₀ : 0 ≤ M₀) (m₁ : 0 ≤ M₁)
    (tl : 0 ≤ t) (tu : t ≤ 1)
    (ks : K=(1-t)*K₀+t*K₁) (ms : M=(1-t)*M₀+t*M₁)
    (us : M*u=(1-t)*M₀*u₀+t*M₁*u₁)
    (vs : K*v=(1-t)*K₀*v₀+t*K₁*v₁)
    (fee : μ=(1-t)*μ₀+t*μ₁)
    (left : Sides K₀ M₀ μ₀ j U V q u₀ v₀ A s)
    (right : Sides K₁ M₁ μ₁ j U V q u₁ v₁ A s) :
    Sides K M μ j U V q u v A s := by
  intro l hl
  have z : M*(-u)=(1-t)*M₀*(-u₀)+t*M₁*(-u₁) := by linarith only [us]
  have e := perspective (A:=A) (s:=s) a m₀ m₁ tl tu ms z q
  simp only [neg_mul,sub_neg_eq_add] at e
  have f := mul_le_mul_of_nonneg_left
    (perspective (A:=A) (s:=s) b k₀ k₁ tl tu ks vs q) hl
  rw [fee]
  linarith only [e,f,mul_le_mul_of_nonneg_left (left l hl) (sub_nonneg.mpr tu),
    mul_le_mul_of_nonneg_left (right l hl) tl]

theorem Sides.scale (g : 0 ≤ z) (f : Sides K M μ j U V q u v A s) :
    Sides (z*K) (z*M) (z*μ) j U V q u v A s := by
  intro l hl
  linarith only [mul_le_mul_of_nonneg_left (f l hl) g]

theorem Sides.priced (g : μ ≤ z) (f : Sides K M μ j U V q u v A s) :
    Sides K M z j U V q u v A s :=
  fun l hl => (f l hl).trans (mul_le_mul_of_nonneg_right g (pow_nonneg hl _))

theorem Sides.atPoint (f : Sides K M μ j U V q u v A s) :
    At K M μ j U V (q+u) (u+v) (A+u*s) s := by
  intro l hl
  rw [show q+u-(u+v)=q-v by ring, show A+u*s-(u+v)*s=A-v*s by ring]
  exact f l hl

theorem Sides.test (f : Sides K M μ j U V q u v A s)
    (line : ∀ y, A+(y-q)*s ≤ V y) :
    Test K M μ j U V (q+u) (u+v) :=
  ⟨A+u*s,s,fun y => by linarith only [line y],f.atPoint⟩

/-- The same argument interpolates nearby tangent offsets inside a
spatial cell, without assuming that either spline is differentiable. -/
theorem Sides.spatial (a : Supported U) (b : Supported V)
    (k : 0 ≤ K) (m : 0 ≤ M) (tl : 0 ≤ t) (tu : t ≤ 1)
    (left : Sides K M μ j U V q u₀ v₀ A s)
    (right : Sides K M μ j U V q u₁ v₁ A s) :
    Sides K M μ j U V q ((1-t)*u₀+t*u₁) ((1-t)*v₀+t*v₁) A s :=
  Sides.mix a b k k m m tl tu (by ring) (by ring) (by ring) (by ring) (by ring)
    left right

/-- For a fixed selection budget only the pass displacement receives
perspective weights. This is also valid with equality at an endpoint. -/
theorem Sides.passes (a : Supported U) (b : Supported V)
    (k : 0 ≤ K) (m₀ : 0 ≤ M₀) (m₁ : 0 ≤ M₁) (m : 0 < M)
    (tl : 0 ≤ t) (tu : t ≤ 1) (ms : M=(1-t)*M₀+t*M₁)
    (left : Sides K M₀ μ₀ j U V q u₀ v₀ A s)
    (right : Sides K M₁ μ₁ j U V q u₁ v₁ A s) :
    Sides K M ((1-t)*μ₀+t*μ₁) j U V q (((1-t)*M₀*u₀+t*M₁*u₁)/M)
      ((1-t)*v₀+t*v₁) A s :=
  Sides.mix a b k k m₀ m₁ tl tu (by ring) ms (mul_div_cancel₀ _ m.ne') (by ring) rfl
    left right

end
end Prophet58.Support

