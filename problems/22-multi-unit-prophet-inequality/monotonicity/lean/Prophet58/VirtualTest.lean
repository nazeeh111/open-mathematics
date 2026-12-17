import Prophet58.VirtualTree
import Prophet58.Information
import Prophet58.HeatBeta

/-! Convex order on the pooled cutoffs via continuous tests having
an affine support at every point of the unit interval. -/
namespace Prophet58.Virtual
noncomputable section
open Set Real MeasureTheory Threshold

structure Test (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  line : ∀ p ∈ Icc (0:ℝ) 1, ∃ s r : ℝ, mix p s r = f p ∧
    ∀ x ∈ Icc (0:ℝ) 1, mix x s r ≤ f x

variable {k m : ℕ} {a : ℝ} {f : ℝ → ℝ}

theorem Test.label (h : Test f) (P : Label) : f P.rate ≤ P.avg f := by
  obtain ⟨s,r,e,z⟩ := h.line _ (rate_range P)
  rw [← e,← avg_mix]
  have b : Continuous (fun x => mix x s r) := by unfold mix;fun_prop
  exact integral_mono_ae (P.finite b) (P.finite h.cont) (P.support.mono z)

theorem affine_avg (k m : ℕ) (s r : ℝ) :
    aggregate k m (fun x => mix x s r) = (k+1:ℝ)*s+(m+2:ℝ)*r := by
  have lin : (fun x => mix x s r) =
      (s-r) • (fun x : ℝ => x) + (fun _ => r) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,mix]
    ring
  rw [lin,← supplied,supply_add _ _
      (by change Continuous (fun x : ℝ => (s-r)*x); fun_prop) continuous_const,
      supply_mul,supplied,aggregate_id,supply_const]
  push_cast
  ring

theorem Test.pool (h : Test f) (k m : ℕ) (ha : ((k:ℝ)+m+3)*a=k+1)
    (hp : a ∈ Icc (0:ℝ) 1) :
    ((k:ℝ)+m+3)*f a ≤ aggregate k m f := by
  obtain ⟨s,r,e,z⟩ := h.line a hp
  have b : Continuous (fun x => mix x s r) := by unfold mix;fun_prop
  have d := supply_mono k (m+1) b h.cont z
  rw [supplied,affine_avg,supplied] at d
  rw [← e, mix]
  refine le_trans (le_of_eq ?_) d
  linear_combination (s-r)*ha

theorem id_test (c : ℝ) : Test (fun x => c*x) := by
  refine ⟨by fun_prop,?_⟩
  intro p _
  exact ⟨c,0,by unfold mix;ring,fun x _ => le_of_eq (by unfold mix;ring)⟩

theorem sq_test (a : ℝ) : Test (fun x => (x-a)^2) := by
  refine ⟨by fun_prop,?_⟩
  intro p _
  refine ⟨2*(p-a)+a^2-p^2,a^2-p^2,by unfold mix;ring,?_⟩
  intro x _
  unfold mix
  linarith only [sq_nonneg (x-p)]

theorem cut_test (u : ℝ) : Test (fun x => (-1)*min x u) := by
  refine ⟨by fun_prop,?_⟩
  intro p _
  rcases le_total p u with e|e
  · refine ⟨-1,0,by rw [min_eq_left e];unfold mix;ring,?_⟩
    intro x _
    unfold mix
    linarith only [min_le_left x u]
  · refine ⟨-u,-u,by rw [min_eq_right e];unfold mix;ring,?_⟩
    intro x _
    unfold mix
    linarith only [min_le_right x u]

def Below (k m : ℕ) (A : Functional) :=
  ∀ f, Test f → A f ≤ aggregate k m f

variable {A R S : Functional}

theorem Below.mean (h : Below k m A) (v : Mass A) :
    A (fun x => x) = (k:ℝ)+1 := by
  have t (c : ℝ) : c*A (fun x => x) ≤ c*((k:ℝ)+1) := by
    have b := h _ (id_test c)
    rw [v.scale] at b
    change _ ≤ aggregate k m (c • (fun x : ℝ => x)) at b
    rwa [← supplied,supply_mul,supplied,aggregate_id] at b
  linarith only [t 1,t (-1)]

theorem Below.layers (h : Below k m A) (v : Mass A) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Beta.capped u (k+m+3) (k+1) ≤ A (fun x => min x u) := by
  have b := h _ (cut_test u)
  rw [v.scale] at b
  change _ ≤ aggregate k m ((-1:ℝ) • (fun x : ℝ => min x u)) at b
  rw [← supplied,supply_mul,capped_mass _ _ hu,show k+(m+1)+2=k+m+3 by omega] at b
  linarith only [b]

theorem variance_beta (h : ((k:ℝ)+m+3)*a=k+1) (hp : a ∈ Icc (0:ℝ) 1) :
    aggregate k m (fun x => (x-a)^2) ≤ a*(1-a) := by
  have b := Heat.central_step (k := k) (m := m) rfl h 0
  simp only [Nat.cast_zero,zero_add,Heat.central_zero,Heat.central_one h,
    mul_zero,add_zero] at b
  change Heat.central k m a 2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+m+3+1 by positivity)
  linarith only [b,mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]

end
end Prophet58.Virtual
