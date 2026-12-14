import Prophet58.Optimum

/-!
A small explicit perturbation rules out a constant supporting quantile.
Spend t^(j+1) at a state with j+1 slots and at least one rejection.
The cost against the beta measure is of strictly smaller order.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory

def lost (t q : ℝ) := max (t-q) 0
def trial (t : ℝ) : Table
  | j, 0 => (j:ℝ)+1
  | j, b+1 => (j:ℝ)+1+(b+1:ℝ)-t^(j+1)

theorem lost_cont (t : ℝ) : Continuous (lost t) := by unfold lost; fun_prop

theorem cost_bound (k m : ℕ) {t : ℝ} (ht : t ∈ unit) :
    supply k m (lost t) ≤ ((k:ℝ)+m+2)*Beta.norm k m*t^(k+2) := by
  let G := fun x => Beta.dens k m x * lost t x
  have c : Continuous G := (dens_cont k m).mul (lost_cont t)
  have e : (∫ x in t..(1:ℝ), G x) = 0 := by
    have h : (∫ x in t..(1:ℝ), G x) = ∫ _ in t..(1:ℝ), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht.2] at hx
      simp [G,lost,max_eq_right (sub_nonpos.mpr hx.1)]
    rw [h]
    simp
  have l : (∫ x in (0:ℝ)..t, G x) ≤ ∫ _ in (0:ℝ)..t, t^(k+1) := by
    apply intervalIntegral.integral_mono_on ht.1 (c.intervalIntegrable _ _)
      (intervalIntegrable_const)
    intro x hx
    have ax : 1-x ≤ 1 := sub_le_self _ hx.1
    have h0 : 0 ≤ 1-x := sub_nonneg.mpr (hx.2.trans ht.2)
    have p : Beta.dens k m x ≤ t^k :=
      (mul_le_of_le_one_right (pow_nonneg hx.1 k) (pow_le_one₀ h0 ax)).trans
        (pow_le_pow_left₀ hx.1 hx.2 k)
    rw [pow_succ]
    exact mul_le_mul p (max_le (sub_le_self _ hx.1) ht.1) (le_max_right _ _)
      (pow_nonneg ht.1 _)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at l
  rw [supply,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (norm_pos k m).le)
  change (∫ x in (0:ℝ)..1, G x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 t)
    (c.intervalIntegrable t 1),e,add_zero,pow_succ t (k+1),mul_comm]
  exact l

theorem good_trial (k M : ℕ) {t : ℝ} (ht : t ∈ unit) :
    Under k M (trial t) ((fun _ => 1) + (-1:ℝ) • lost t) := by
  intro j _ b _ q hq
  have a : 0 ≤ lost t q := le_max_right _ _
  have d : t-q ≤ lost t q := le_max_left _ _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases b with
  | zero =>
    rw [cell,trial,div_self (by positivity)]
    linarith only [a]
  | succ b =>
    have hi : trial t j b ≤ (j:ℝ)+1+b := by
      cases b with
      | zero => simp [trial]
      | succ b => rw [trial,Nat.cast_succ]; exact sub_le_self _ (pow_nonneg ht.1 _)
    rw [cell,trial]
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (mix_mono hq.1 hq.2 le_rfl hi)) ?_
    cases j with
    | zero =>
      simp only [prev,mix,Nat.cast_zero,zero_add,pow_one]
      linarith only [d,mul_nonneg (show (0:ℝ) ≤ b by positivity) hq.1]
    | succ j =>
      have h : (t-q)*t^(j+1) ≤ lost t q := by
        exact (mul_le_mul_of_nonneg_right d (pow_nonneg ht.1 _)).trans
          (mul_le_of_le_one_right a (pow_le_one₀ ht.1 ht.2))
      rw [prev,trial,mix,Nat.cast_succ,pow_succ t (j+1)]
      linarith only [h]

theorem Optimal.strict {k m : ℕ} {D : Table} (opt : Optimal k m D) :
    1 < value k m D := by
  let B := ((k:ℝ)+m+2)*Beta.norm k m
  have h : 0 < B := mul_pos (by positivity) (norm_pos _ _)
  let t := 1/(1+B)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ∈ unit := ⟨ht.le,(div_le_iff₀ (by positivity : 0 < 1+B)).mpr (by linarith)⟩
  have lt : B*t < 1 := by
    rw [show t = 1/(1+B) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have u := cost_bound k m hu
  have v : supply k m (lost t) < t^(k+1) := by
    exact lt_of_le_of_lt u (by
      change B*t^(k+2) < _
      rw [pow_succ t (k+1),← mul_assoc,mul_right_comm]
      exact mul_lt_of_lt_one_left (by positivity) lt)
  have c : Continuous ((-1:ℝ) • lost t) := continuous_const.mul (lost_cont t)
  have b := opt.arbitrary (continuous_const.add c) (good_trial k (m+1) hu)
  change supply k m ((fun _ => 1) + (-1:ℝ) • lost t) ≤ _ at b
  rw [supply_add k m continuous_const c,unit_mass,supply_mul,trial] at b
  have p : 0 < (k:ℝ)+1+(m+1:ℝ)-t^(k+1) := by
    linarith only [pow_le_one₀ hu.1 hu.2 (n := k+1),
      show 0 ≤ (k:ℝ) by positivity,show 0 ≤ (m:ℝ) by positivity]
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [v,b]

end
end Prophet58.Threshold
