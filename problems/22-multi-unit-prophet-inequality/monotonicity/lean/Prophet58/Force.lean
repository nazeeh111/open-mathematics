import Prophet58.Calibrated

/-!
Recover the mass above the support cut directly from continuous tests.
The inequality on one side is enough for a cutoff bound. The two
approximations show that there is equality.
-/

namespace Prophet58
noncomputable section
open MeasureTheory Set Filter Topology

namespace Calibration

def weight (p q : ℝ) := if p < q then 1-q else 0
def ramp (p z : ℝ) (n : ℕ) (q : ℝ) :=
  min 1 (max 0 (z+n*(q-p))) * (1-q)

theorem continuous_ramp (p z : ℝ) (n : ℕ) : Continuous (ramp p z n) := by
  unfold ramp
  fun_prop

theorem ramp_range (p z : ℝ) (n : ℕ) {q : ℝ} (hq : q ∈ Threshold.unit) :
    0 ≤ ramp p z n q ∧ ramp p z n q ≤ 1-q :=
  ⟨mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sub_nonneg.mpr hq.2),
    mul_le_of_le_one_left (sub_nonneg.mpr hq.2) (min_le_left _ _)⟩

theorem ramp_limit (p z q : ℝ) (hq : q ≠ p) :
    Tendsto (fun n => ramp p z n q) atTop (𝓝 (weight p q)) := by
  rcases lt_or_gt_of_ne hq with h|h
  · have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (z/(p-q))
    apply tendsto_const_nhds.congr'
    filter_upwards [ev] with n hn
    have hm : z ≤ (n:ℝ)*(p-q) := (div_le_iff₀ (by linarith)).mp hn
    have hs : z+(n:ℝ)*(q-p) ≤ 0 := by linarith only [hm]
    simp [weight,ramp,not_lt.mpr h.le,max_eq_left hs]
  · have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((1-z)/(q-p))
    apply tendsto_const_nhds.congr'
    filter_upwards [ev] with n hn
    have hm : 1-z ≤ (n:ℝ)*(q-p) := (div_le_iff₀ (by linarith)).mp hn
    have hs : 1 ≤ z+(n:ℝ)*(q-p) := by linarith only [hm]
    simp [weight,ramp,h,min_eq_left (hs.trans (le_max_right _ _))]

theorem aggregate_limit (p z : ℝ) (k m : ℕ) :
    Tendsto (fun n => aggregate k m (ramp p z n)) atTop (𝓝 (aggregate k m (weight p))) := by
  have h (φ : ℝ → ℝ) :
      aggregate k m φ = ((k:ℝ)+m+3) * (Beta.norm k (m+1) *
          (∫ x in Ioc (0:ℝ) 1, Beta.dens k (m+1) x * φ x)) := by
    rw [aggregate,intervalIntegral.integral_of_le zero_le_one]
  simp only [h]
  apply Tendsto.const_mul
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun x => ‖Beta.dens k (m+1) x‖)
  · exact fun n => ((Threshold.dens_cont k (m+1)).mul (continuous_ramp p z n)).aestronglyMeasurable
  · exact (Threshold.dens_cont k (m+1)).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h' := ramp_range p z n (Ioc_subset_Icc_self hx)
    rw [norm_mul,Real.norm_of_nonneg h'.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.trans (sub_le_self _ hx.1.le))
  · have ne : ∀ᵐ x : ℝ ∂volume, x ≠ p := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae ne] with x hx
    exact (ramp_limit p z x hx).const_mul _

theorem sandwich {p : ℝ} {j b : ℕ} {A : Functional}
    (s : Schedule p j b A) (n : ℕ) :
    A (ramp p 0 n) + A id ≤ (j:ℝ) ∧ (j:ℝ) ≤ A (ramp p 1 n) + A id := by
  induction s with
  | exhausted b => simp
  | forced j P hi =>
    have h : P.avg (ramp p 0 n) ≤ 1-P.rate := by
      have u : P.avg (ramp p 0 n) ≤ P.avg (fun x => mix x 0 1) := by
        apply integral_mono_ae (P.finite (continuous_ramp p 0 n))
          (P.finite (by unfold mix; fun_prop))
        exact P.support.mono (fun x hx => by simpa [mix] using (ramp_range p 0 n hx).2)
      rw [avg_mix] at u; simpa [mix] using u
    have g : P.avg (ramp p 1 n) = 1-P.rate := by
      have u : P.avg (ramp p 1 n) = P.avg (fun x => mix x 0 1) := by
        apply integral_congr_ae
        filter_upwards [hi] with x hx
        have hx' : 1 ≤ 1+n*(x-p) := le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx))
        simp [ramp,mix,min_eq_left (hx'.trans (le_max_right _ _))]
      rw [avg_mix] at u; simpa [mix] using u
    simp only [Nat.cast_succ,g,← mul_add]
    change ((j:ℝ)+1)*(P.avg (ramp p 0 n)+P.rate) ≤ _ ∧
       _ ≤ ((j:ℝ)+1)*(1-P.rate+P.rate)
    rw [sub_add_cancel,mul_one]
    exact ⟨mul_le_of_le_one_right (by positivity) (by linarith only [h]),le_rfl⟩
  | @visit j b S T P hp hc hi _ _ l r =>
    have u : P.rate ≤ 1 := (rate_range P).2
    have h : P.avg (ramp p 0 n) = 0 := by
      have e : P.avg (ramp p 0 n) = P.avg (fun _ => 0) := by
        apply integral_congr_ae
        filter_upwards [hi] with x hx
        have a : 0 + n*(x-p) ≤ 0 := by
          rw [zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hx)
        rw [ramp,max_eq_left a,min_eq_right zero_le_one,zero_mul]
      simpa [Label.avg] using e
    have g : 0 ≤ P.avg (ramp p 1 n) := integral_nonneg_of_ae
      (P.support.mono (fun x hx => (ramp_range p 1 n hx).1))
    have x := mix_mono hp.le u l.1 r.1
    have y := mix_mono hp.le u l.2 r.2
    rw [mix_add] at x y
    simp only [join,h,zero_add,Nat.cast_succ]
    change mix _ _ _ + (P.rate + mix _ _ _) ≤ _ ∧
      _ ≤ P.avg (ramp p 1 n)+mix _ _ _ + (P.rate + mix _ _ _)
    rw [Nat.cast_succ] at x y
    unfold mix at *
    constructor <;> linarith only [g,x,y]

end Calibration
end
end Prophet58
