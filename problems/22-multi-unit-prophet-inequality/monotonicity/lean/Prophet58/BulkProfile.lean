import Prophet58.Tree

/-! Analytic conditions used by the local cost comparison. -/
namespace Prophet58.Bulk
noncomputable section

structure Profile (f : ℝ → ℝ) : Prop where
  range : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → 0 < f x ∧ f x ≤ 2/5
  curve : ∀ {p x y : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ x → y ≤ 1 → x ≤ y →
    ∃ b : ℝ, 0 < b ∧ b ≤ 2/5 ∧ b-4*(y-x) ≤ f x ∧ b-4*(y-x) ≤ f y ∧
      p*(1-p)*(y-x)^2 ≤ 2*b*(f (mix p x y)-mix p (f x) (f y))

theorem Profile.concave_ordered {f : ℝ → ℝ} (h : Profile f) {p x y : ℝ}
    (hp : 0 ≤ p) (hb : p ≤ 1) (hx : 0 ≤ x) (hy : y ≤ 1) (e : x ≤ y) :
    0 ≤ f (mix p x y)-mix p (f x) (f y) := by
  obtain ⟨b,v,_,_,_,s⟩ := h.curve hp hb hx hy e
  have w := sub_nonneg.mpr hb
  exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ p*(1-p)*(y-x)^2).trans s)
    (by positivity)

theorem Profile.concave {f : ℝ → ℝ} (h : Profile f) {p x y : ℝ}
    (hp : 0 ≤ p) (hb : p ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ f (mix p x y)-mix p (f x) (f y) := by
  rcases le_total x y with e|e
  · exact h.concave_ordered hp hb hx hy' e
  have sw (u v : ℝ) : mix p u v = mix (1-p) v u := by unfold mix;ring
  rw [sw x y,sw (f x) (f y)]
  exact h.concave_ordered (sub_nonneg.mpr hb) (sub_le_self _ hp) hy hx' e

theorem common_mix (p x : ℝ) : mix p x x = x := by unfold mix;ring

end
end Prophet58.Bulk
