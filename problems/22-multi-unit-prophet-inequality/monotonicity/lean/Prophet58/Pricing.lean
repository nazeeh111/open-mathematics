import Prophet58.Reference
import Mathlib.Analysis.Convex.Integral

/-!
A continuous test F of the pooled labels is used with its actual support
cut. The allowance e is paid per rejection, and z is the credit per unit
of forced deficit. The test needs convexity only on the interior side.
-/

namespace Prophet58
noncomputable section
open Set MeasureTheory

variable {F g : ℝ → ℝ} {p e z : ℝ}

structure Tariff (p : ℝ) (g F : ℝ → ℝ) (e z : ℝ) : Prop where
  allowance : 0 ≤ e
  continuous : Continuous F
  convex : ConvexOn ℝ (Icc 0 p) F
  interior : ∀ x, 0 < x → x ≤ p → g x ≤ F x + e*(1-x)
  forced : ∀ x, p ≤ x → x ≤ 1 → z*(1-x) ≤ F x

theorem charge {k m : ℕ} {t : Tree} {A : Functional} {r : ℝ}
    (rule : Tariff p g F e z)
    (pool : Pooled k m r A) (costs : Priced p (m+2) t A) :
    sumFee g t + z*deficit t ≤ r*aggregate k m F + e*(m+2:ℝ) := by
  have hj : ∀ P : Label, 0 < P.rate → P.rate ≤ p → (∀ᵐ x ∂P.μ, x ≤ p) →
      g P.rate ≤ P.avg F + e*(1-P.rate) := by
    intro P hp hu hi
    have s : ∀ᵐ x ∂P.μ, x ∈ Icc (0:ℝ) p :=
      (P.support.and hi).mono (fun _ h => ⟨h.1.1,h.2⟩)
    have u : F P.rate ≤ P.avg F := rule.convex.map_integral_le
      rule.continuous.continuousOn isClosed_Icc (f := fun x => x)
      s (P.finite continuous_id) (P.finite rule.continuous)
    exact (rule.interior _ hp hu).trans (add_le_add u le_rfl)
  have ht : ∀ P : Label, (∀ᵐ x ∂P.μ, p ≤ x) → z*(1-P.rate) ≤ P.avg F := by
    intro P hi
    have h : Continuous (fun x => mix x 0 z) := by unfold mix; fun_prop
    have h₁ : P.avg (fun x => mix x 0 z) ≤ P.avg F := by
      refine integral_mono_ae (P.finite h) (P.finite rule.continuous) ?_
      filter_upwards [hi,P.support] with x hx hu
      simpa only [mix,mul_zero,zero_mul,zero_add,mul_comm] using rule.forced _ hx hu.2
    rw [avg_mix] at h₁
    simpa only [mix,mul_zero,zero_mul,zero_add,mul_comm] using h₁
  have h := costs F g e z rule.allowance hj ht
  rw [pool F rule.continuous] at h
  push_cast at h
  exact h

/-- Given an increasing convex hinge payment H, use z = H(p)/(1-p).
At an interior visit the test is H. Above the support cut it is the
affine rebate for the forced suffix. -/
def trimmed (H : ℝ → ℝ) (z x : ℝ) := min (H x) (z*(1-x))

theorem trimming {H : ℝ → ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hz : 0 ≤ z) (he : H p = z*(1-p))
    (hc : Continuous H) (hv : ConvexOn ℝ (Icc 0 p) H)
    (hu : MonotoneOn H (Icc 0 1))
    (hpay : ∀ x, 0 < x → x ≤ p → g x ≤ H x) :
    Tariff p g (trimmed H z) 0 z := by
  have a : p ∈ Icc (0:ℝ) 1 := ⟨hp,hp1.le⟩
  have h : EqOn H (trimmed H z) (Icc 0 p) := by
    intro x hx
    apply Eq.symm
    apply min_eq_left
    apply le_trans (hu ⟨hx.1,hx.2.trans hp1.le⟩ a hx.2)
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hz
  refine ⟨le_rfl, hc.min (continuous_const.mul (continuous_const.sub continuous_id')),
    hv.congr h,?_,?_⟩
  · intro x h1 h2
    rw [← h ⟨h1.le,h2⟩,zero_mul,add_zero]
    exact hpay x h1 h2
  · intro x h1 h2
    apply le_min _ le_rfl
    apply le_trans _ (hu a ⟨hp.trans h1,h2⟩ h1)
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h1 _) hz

theorem clamped_price {a b x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ u → 0 ≤ f u) :
    b*(1-x)*f (max 1 (x/a)) ≤ b*(1-a)*f (x/a) + b*f 1*(1-x) := by
  have hi := hf (x/a) (div_nonneg hx ha.le)
  rcases le_total x a with h | h
  · rw [max_eq_left ((div_le_one ha).mpr h),mul_right_comm b (1-x)]
    exact le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ha1)) hi)
  · rw [max_eq_right ((one_le_div ha).mpr h)]
    apply le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left h 1) hb) hi)
    exact mul_nonneg (mul_nonneg hb (hf 1 zero_le_one)) (sub_nonneg.mpr hx')

end
end Prophet58
