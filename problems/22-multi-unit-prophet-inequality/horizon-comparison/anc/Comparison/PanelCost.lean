import Comparison.GeomLevels

/-! Transforming both budgets. The take coefficient is interpolated
with weights proportional to K and the pass coefficient with weights
proportional to M. The tests are pointwise, so the two coefficients
can be chosen separately at every time and at every parent level. -/
namespace Prophet58.Encounter
noncomputable section
open Set
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800

structure Bill (L j : ℕ) (t δ K M s μ u v y : ℝ) (W H : ℝ → ℝ) : Prop where
  trial : Door L t δ s u v
  price : ∀ x ∈ Icc 0 y, ∀ z ∈ Icc y 1, ∀ l : ℝ, 0 ≤ l →
    l*K*(W x-W y+u*(y-x)) + M*(W z-W y+v*(y-z)) ≤ H z+μ*l^(j+1)

variable {L j : ℕ} {t a b δ K M s μ u v y p r s₀ s₁ μ₀ μ₁ u₀ u₁ v₀ v₁ t₀ t₁ : ℝ}
  {W H W₀ W₁ H₀ H₁ : ℝ → ℝ}

theorem switch (l : 0 ≤ p) (h : p ≤ 1) (a0 : 0 ≤ a) (a1 : 0 ≤ b)
    (g : 0 < K) (k : K=mix p a b) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ K*r=p*a ∧ K*(1-r)=(1-p)*b := by
  let r := p*a/K
  have e : K*r = p*a := mul_div_cancel₀ _ g.ne'
  have f : K*(1-r) = (1-p)*b := by
    rw [mul_sub,mul_one,e,k,mix]
    ring
  exact ⟨r,div_nonneg (mul_nonneg l a0) g.le,sub_nonneg.mp
    (nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr h) a1).trans f.ge) g),e,f⟩

theorem Bill.selection (pl : 0 ≤ p) (pr : p ≤ 1)
    (h : K=mix p a b) (l : 0 ≤ r) (g : r ≤ 1) (c : K*r=p*a)
    (x₀ : Bill L j t δ a M s₀ μ₀ u₀ v y W H)
    (x₁ : Bill L j t δ b M s₁ μ₁ u₁ v y W H) :
    Bill L j t δ K M (mix r s₀ s₁) (mix p μ₀ μ₁) (mix r u₀ u₁) v y W H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have e := mix_mono l g x₀.trial.edge x₁.trial.edge
    unfold mix at e ⊢
    linarith only [e]
  · intro x hx
    have e := mix_mono l g (x₀.trial.bound x hx) (x₁.trial.bound x hx)
    unfold mix at e ⊢
    linarith only [e]
  intro x hx z hz w hw
  have f := mix_mono pl pr (x₀.price x hx z hz w hw) (x₁.price x hx z hz w hw)
  have e : K*mix r u₀ u₁ = p*a*u₀+(1-p)*b*u₁ := by
    have b' : K*(1-r)=(1-p)*b := by rw [mul_sub,mul_one,c,h,mix]; ring
    rw [mix,mul_add,← mul_assoc K r,← mul_assoc K (1-r),c,b']
  rw [mul_add (w*K),← mul_assoc (w*K) _ (y-x),mul_assoc w K (mix r u₀ u₁),e]
  rw [h]
  unfold mix at f ⊢
  linarith only [f]

theorem Bill.passes (pl : 0 ≤ p) (pr : p ≤ 1)
    (h : M=mix p a b) (l : 0 ≤ r) (g : r ≤ 1) (c : M*r=p*a)
    (x₀ : Bill L j t t₀ K a s₀ μ₀ u v₀ y W H)
    (x₁ : Bill L j t t₁ K b s₁ μ₁ u v₁ y W H) :
    Bill L j t (mix r t₀ t₁) K M (mix r s₀ s₁) (mix p μ₀ μ₁)
      u (mix r v₀ v₁) y W H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have e := mix_mono l g x₀.trial.edge x₁.trial.edge
    unfold mix at e ⊢
    linarith only [e]
  · intro x hx
    have e := mix_mono l g (x₀.trial.bound x hx) (x₁.trial.bound x hx)
    unfold mix at e ⊢
    linarith only [e]
  intro x hx z hz w hw
  have f := mix_mono pl pr (x₀.price x hx z hz w hw) (x₁.price x hx z hz w hw)
  have e : M*mix r v₀ v₁ = p*a*v₀+(1-p)*b*v₁ := by
    have b' : M*(1-r)=(1-p)*b := by rw [mul_sub,mul_one,c,h,mix]; ring
    rw [mix,mul_add,← mul_assoc M r,← mul_assoc M (1-r),c,b']
  rw [mul_add M,← mul_assoc M _ (y-z),e,h]
  unfold mix at f ⊢
  linarith only [f]

theorem Bill.time (l : 0 ≤ p) (g : p ≤ 1)
    (x₀ : Bill L j t₀ δ K M s μ u₀ v₀ y W₀ H₀)
    (x₁ : Bill L j t₁ δ K M s μ u₁ v₁ y W₁ H₁) :
    Bill L j (mix p t₀ t₁) δ K M s μ (mix p u₀ u₁) (mix p v₀ v₁) y
      (fun x => mix p (W₀ x) (W₁ x)) (fun x => mix p (H₀ x) (H₁ x)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have e := mix_mono l g x₀.trial.edge x₁.trial.edge
    unfold mix at e ⊢
    linarith only [e]
  · intro x hx
    have e := mix_mono l g (x₀.trial.bound x hx) (x₁.trial.bound x hx)
    unfold mix at e ⊢
    linarith only [e]
  intro x hx z hz w hw
  have e := mix_mono l g (x₀.price x hx z hz w hw) (x₁.price x hx z hz w hw)
  unfold mix at e ⊢
  linarith only [e]

#print axioms Bill.time
#print axioms Bill.selection
#print axioms Bill.passes
end
end Prophet58.Encounter
