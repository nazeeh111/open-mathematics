import HeatMass
import AveragedPenalty
import AreaScale
import PositiveLoss

section

/-!
The improper integral in the surface-area constant converges. On either
side of the unit interval a half-unit translation gives an exponential
upper bound for the Gaussian tail.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace IntegerLatticeTiles
noncomputable section

variable {b x y v r : ℝ}

theorem density_tail (hb : 0 < b) (h : y^2 + 1/4 ≤ x^2) :
    densityOne b x ≤ Real.exp (-1/(8*b)) * densityOne b y := by
  rw [densityOne,densityOne,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (amplitude_pos b).le
  apply Real.exp_le_exp.mpr
  rw [show -1/(8*b) + -(y^2)/(2*b) = -(y^2+1/4)/(2*b) by ring]
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

theorem missing_mass (hb : 0 < b) :
    1 - intervalMass b (amplitude b) ≤ 2 * Real.exp (-1/(8*b)) := by
  let s := Ico (-(1/2 : ℝ)) (1/2)
  let c := Real.exp (-1/(8*b))
  let f (a x : ℝ) := densityOne b (x+a)
  have one (a : ℝ) : (∫ x, f a x) = 1 := by
    unfold f
    rw [integral_add_right_eq_self,gaussian_unit hb]
  have hi (a : ℝ) : Integrable (f a) :=
    Integrable.of_integral_ne_zero ((one a).trans_ne one_ne_zero)
  have hh : Integrable (fun x => c * f (1/2) x + c * f (-(1/2)) x) :=
    ((hi _).const_mul c).add ((hi _).const_mul c)
  have q (x : ℝ) : 0 < c * densityOne b x :=
    mul_pos (Real.exp_pos _) (mul_pos (amplitude_pos b) (Real.exp_pos _))
  have major (x : ℝ) : sᶜ.indicator (densityOne b) x ≤
      c * f (1/2) x + c * f (-(1/2)) x := by
    unfold f
    by_cases hx : x ∈ sᶜ
    · rw [indicator_of_mem hx]
      rcases lt_or_ge x (-(1/2 : ℝ)) with left|right
      · apply le_add_of_le_of_nonneg _ (q _).le
        exact density_tail hb (by linarith only [left])
      · have h : 1/2 ≤ x := le_of_not_gt (fun h => hx ⟨right,h⟩)
        exact (density_tail hb (y := x + -(1/2)) (by linarith only [h])).trans
          (le_add_of_nonneg_left (q _).le)
    rw [indicator_of_not_mem hx]
    exact add_nonneg (q _).le (q _).le
  have hm : MeasurableSet s := measurableSet_Ico
  have h := integral_mono ((gaussian_integrable hb).indicator hm.compl) hh major
  rw [integral_indicator hm.compl,integral_add ((hi _).const_mul c) ((hi _).const_mul c),
    integral_const_mul,integral_const_mul,one,one] at h
  have e := integral_add_compl hm (gaussian_integrable hb)
  rw [gaussian_unit hb] at e
  change 1 - (∫ x in s, densityOne b x) ≤ 2*c
  linarith only [h,e]

def decay (v : ℝ) := 1 / (8*v)

theorem decay_pos (hv : 0 < v) : 0 < decay v := by unfold decay; positivity

theorem loss_decay (hv : 0 < v) (hr : 4/decay v ≤ r) :
    loss v r ≤ 4 * Real.exp (-(decay v)*r) := by
  have hc := decay_pos hv
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  let b := v/(1+r)
  let q := intervalMass b (amplitude b)
  let e := Real.exp (-(decay v)*r)
  have hq : 0 < q := intervalMass_pos (amplitude_pos _)
  have he : 4 * e ≤ 1 := by
    unfold e
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [(div_le_iff₀ hc).mp hr]
  have hu : 1 - q ≤ 2 * e := by
    apply (missing_mass (show 0 < b by unfold b; positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [show -1/(8*b) = -decay v * (1+r) by unfold b decay; field_simp]
    linarith only [hc]
  have hhalf : 1/2 ≤ q := by linarith only [hu,he]
  have hi : q⁻¹ ≤ 1+4*e := by
    rw [inv_le_iff_one_le_mul₀ hq]
    have hpos : 0 < e := Real.exp_pos _
    nlinarith only [hu,mul_le_mul_of_nonneg_right hhalf hpos.le]
  change -Real.log q ≤ 4*e
  linarith only [Real.one_sub_inv_le_log_of_pos hq,hi]
def gainUpper (v t : ℝ) := gain (loss v) t + (4/decay v) * Real.exp (-decay v*t)

theorem upper_antitone (hv : 0 < v) :
    AntitoneOn (gainUpper v) (Ici (4/decay v)) := by
  have hc := decay_pos hv
  have step (t : ℝ) (ht : t ∈ Ici (4/decay v)) :
      DifferentiableAt ℝ (gainUpper v) t ∧ deriv (gainUpper v) t ≤ 0 := by
    have hp : 0 < t := (show 0 < 4/decay v by positivity).trans_le ht
    have he := ((((hasDerivAt_id' t).const_mul (-decay v)).exp).const_mul (4/decay v))
    have d := (gain_deriv (loss_continuous hv) hp).add he
    refine ⟨d.differentiableAt,?_⟩
    unfold gainUpper
    rw [d.deriv]
    convert sub_nonpos.mpr (loss_decay hv ht) using 1
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (step x hx).1.continuousAt.continuousWithinAt
  · exact fun x hx => (step x (interior_subset hx)).1.differentiableWithinAt
  · exact fun x hx => (step x (interior_subset hx)).2

theorem gain_inc (hv : 0 < v) : MonotoneOn (gain (loss v)) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := gain_deriv (loss_continuous hv) hx
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(hd x hp).deriv]
    exact (loss_pos hv hp.le).le

theorem total_gain (hv : 0 < v) :
    ∃ I : ℝ, 0 < I ∧ Tendsto (gain (loss v)) atTop (𝓝 I) := by
  let G := gain (loss v)
  let S := G '' Ioi 0
  let T := 4 / decay v
  have hc := decay_pos hv
  have ht : 0 < T := by unfold T; positivity
  have h1 : G 1 ∈ S := ⟨1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  have hs : S.Nonempty := ⟨_,h1⟩
  have he (t : ℝ) : G t ≤ gainUpper v t :=
    le_add_of_nonneg_right (by positivity : 0 ≤ (4/decay v) * Real.exp (-decay v*t))
  have hbd : BddAbove S := by
    refine ⟨gainUpper v T,?_⟩
    rintro _ ⟨t,ht',rfl⟩
    rcases le_total t T with hh|hh
    · exact (gain_inc hv ht' ht hh).trans (he T)
    · exact (he t).trans (upper_antitone hv (show T ∈ Ici T from le_refl T) hh hh)
  refine ⟨sSup S,(gain_pos hv zero_lt_one).trans_le (le_csSup hbd h1),?_⟩
  apply tendsto_order.2
  constructor
  · intro b hlt
    have hr : ∃ R : ℝ, 0 < R ∧ b < G R := by
      by_contra! h
      apply (not_le_of_gt hlt)
      apply csSup_le hs
      rintro _ ⟨R,hR,rfl⟩
      exact h R hR
    obtain ⟨R,hR,hR'⟩ := hr
    filter_upwards [eventually_ge_atTop R] with t h
    exact hR'.trans_le (gain_inc hv hR (hR.trans_le h) h)
  · intro b hlt
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h
    exact lt_of_le_of_lt (le_csSup hbd (show G t ∈ S from ⟨t,h,rfl⟩)) hlt

#print axioms missing_mass
#print axioms total_gain
end

end IntegerLatticeTiles

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace IntegerLatticeTiles

/-- A bounded primitive controls the difference between the bulk information
and the surface term at all positive times in a fixed compact interval. -/
def Condition (K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k + 1)))) (a T : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ B : ℝ, a < B → ∀ b : ℝ, 2 * B < b →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ < T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∃ W : ℝ → ℝ, ∀ t ∈ Icc t₀ T,
        |W t| ≤ M ∧ ∃ W' : ℝ, HasDerivAt W W' t ∧
          t * W' + Real.sqrt (2 * a) * (1 - 2 * B / b) * (1 - L / Real.sqrt B) ≤
            (normalizedArea (K k) / Real.sqrt ((k : ℝ) + 1)) / Real.sqrt 2 + ε

end IntegerLatticeTiles

end

section

/-!
Scalar passage from the differential estimates to the surface-area gap.
The lower endpoint of the time interval is chosen before the dimension.
The constants controlling the bounded primitive can depend on the two
cutoffs, but must be uniform in that lower endpoint.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace IntegerLatticeTiles

noncomputable section

private theorem profile_lower_truncated {v t R : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hR : 0 < R) (hc : R ≤ v / t) :
    (1 / 2 + gain (loss v) R) / (t + v) * t ≤ profile (loss v) v t := by
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t / v by positivity)
  have hfrac : 1 - (1 + t / v)⁻¹ = t / (t + v) := by
    field_simp
    ring_nf
    simp
  rw [hfrac] at hlog
  have hg := gain_inc hv hR (div_pos hv ht) hc
  have hprod := mul_le_mul_of_nonneg_left hg (show 0 ≤ t / (t + v) by positivity)
  unfold profile referenceEntropy
  calc
    _ = (t / (t + v)) / 2 + t / (t + v) * gain (loss v) R := by ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hlog (by norm_num)) hprod

/-- A finite part of the loss integral suffices for a uniform margin. -/
theorem entropyProfile_margin_of_lt {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (h : a < (1 / 2 + gain (loss entropyScale) R) / entropyScale) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t ≤ T → (a + δ) * t ≤ entropyProfile t := by
  let v := entropyScale
  have hv : 0 < v := entropyScale_pos
  let p := 1 / 2 + gain (loss v) R
  let δ := (p / v - a) / 2
  change a < p / v at h
  have hd : 0 < δ := by unfold δ; linarith only [h]
  have hsm : a + δ < p / v := by unfold δ; linarith only [h]
  have hsum : 0 < a + δ := by positivity
  have hT : 0 < p / (a + δ) - v := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ hsum, mul_comm]
    exact (lt_div_iff₀ hv).mp hsm
  refine ⟨min (v / R) (p / (a + δ) - v), δ, lt_min (div_pos hv hR) hT, hd, ?_⟩
  intro t ht htT
  obtain ⟨htR, htd⟩ := le_min_iff.mp htT
  have hc : R ≤ v / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (le_div_iff₀ hR).mp htR
  have hbound : a + δ ≤ p / (t + v) := by
    rw [le_div_iff₀ (add_pos ht hv), mul_comm]
    exact (le_div_iff₀ hsum).mp (le_sub_iff_add_le.mp htd)
  exact (mul_le_mul_of_nonneg_right hbound ht.le).trans
    (profile_lower_truncated hv ht hR hc)

theorem entropyProfile_margin :
    ∃ a : ℝ, 1 / (2 * entropyScale) < a ∧ ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t ≤ T → (a + δ) * t ≤ entropyProfile t := by
  have hv := entropyScale_pos
  have hg := gain_pos hv (show (0 : ℝ) < 1 by norm_num)
  have lt : 1 / (2 * entropyScale) <
      (1 / 2 + gain (loss entropyScale) 1) / entropyScale := by
    rw [show 1 / (2 * entropyScale) = (1 / 2) / entropyScale by
      field_simp]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hg) hv
  obtain ⟨a, ha, hb⟩ := exists_between lt
  exact ⟨a, ha, entropyProfile_margin_of_lt zero_lt_one ((by positivity : 0 < 1 / (2 * entropyScale)).trans ha) hb⟩

private theorem choose_log_interval {T M d : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hd : 0 < d) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < T ∧ 2 * M < d * (Real.log T - Real.log t₀) := by
  have hp : 0 < (2 * M + 1) / d := by positivity
  refine ⟨Real.exp (Real.log T - (2 * M + 1) / d), Real.exp_pos _, ?_, ?_⟩
  · exact (Real.exp_lt_exp.mpr (sub_lt_self _ hp)).trans_eq (Real.exp_log hT)
  · rw [Real.log_exp, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
    exact lt_add_of_pos_right _ zero_lt_one

private theorem no_log_drop {T M d t₀ : ℝ} {W : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hlt : t₀ < T) (hlog : 2 * M < d * (Real.log T - Real.log t₀))
    (hW : ∀ t ∈ Icc t₀ T, |W t| ≤ M ∧ ∃ p, HasDerivAt W p t ∧ t * p + d ≤ 0) : False := by
  let F := fun t => W t + d * Real.log t
  have step (t : ℝ) (ht : t ∈ Icc t₀ T) :
      DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    have hp := ht₀.trans_le ht.1
    obtain ⟨p, hder, hbound⟩ := (hW t ht).2
    have h : HasDerivAt F (p + d * t⁻¹) t :=
      hder.add ((Real.hasDerivAt_log hp.ne').const_mul d)
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add, mul_left_comm t d, mul_inv_cancel₀ hp.ne', mul_one, mul_zero]
    exact hbound
  have hanti : AntitoneOn F (Icc t₀ T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
    · exact fun x hx => (step x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (step x (interior_subset hx)).1.differentiableWithinAt
    · exact fun x hx => (step x (interior_subset hx)).2
  have hleft : t₀ ∈ Icc t₀ T := ⟨le_rfl, hlt.le⟩
  have hright : T ∈ Icc t₀ T := ⟨hlt.le, le_rfl⟩
  have h1 := hanti hleft hright hlt.le
  have h2 := (abs_le.mp (hW t₀ hleft).1).2
  have h3 := (abs_le.mp (hW T hright).1).1
  unfold F at h1
  linarith only [h1, h2, h3, hlog]

private theorem choose_flow_cutoffs {a d : ℝ} (hd : d < Real.sqrt (2 * a)) (L : ℝ) :
    ∃ B : ℝ, a < B ∧ ∃ b : ℝ, 2 * B < b ∧
      d < Real.sqrt (2 * a) * (1 - 2 * B / b) * (1 - L / Real.sqrt B) := by
  have hroot : Tendsto Real.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x ^ 2)] with B hB
    exact (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x).symm.le.trans (Real.sqrt_le_sqrt hB))
  have hdiv : Tendsto (fun B : ℝ => L / Real.sqrt B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  have h1 : Tendsto (fun B : ℝ => Real.sqrt (2 * a) * (1 - L / Real.sqrt B))
      atTop (𝓝 (Real.sqrt (2 * a))) := by
    simpa only [sub_zero, mul_one] using (hdiv.const_sub 1).const_mul (Real.sqrt (2 * a))
  obtain ⟨B, hB, hg⟩ := ((eventually_gt_atTop a).and (h1.eventually (Ioi_mem_nhds hd))).exists
  change d < Real.sqrt (2 * a) * (1 - L / Real.sqrt B) at hg
  have hdiv' : Tendsto (fun b : ℝ => 2 * B / b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto
      (fun b : ℝ => Real.sqrt (2 * a) * (1 - 2 * B / b) * (1 - L / Real.sqrt B))
      atTop (𝓝 (Real.sqrt (2 * a) * (1 - L / Real.sqrt B))) := by
    simpa only [sub_zero, mul_one] using
      ((hdiv'.const_sub 1).const_mul (Real.sqrt (2 * a))).mul_const (1 - L / Real.sqrt B)
  obtain ⟨b, hb, hs⟩ := ((eventually_gt_atTop (2 * B)).and
    (h2.eventually (Ioi_mem_nhds hg))).exists
  exact ⟨B, hB, b, hb, hs⟩

/-- First choose the two cutoffs and a log-time interval. Only then does
the eventual estimate in the dimension enter. -/
theorem Condition.eventually_lower {K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k + 1)))}
    {a T d : ℝ} (h : Condition K a T) (hT : 0 < T) (hd : d < Real.sqrt (2 * a)) :
    ∀ᶠ k in atTop, d ≤ (normalizedArea (K k) / Real.sqrt ((k : ℝ) + 1)) / Real.sqrt 2 := by
  obtain ⟨L, _, hL⟩ := h
  obtain ⟨B, hB, b, hb, hs⟩ := choose_flow_cutoffs hd L
  obtain ⟨M, hM, hf⟩ := hL B hB b hb
  let D := Real.sqrt (2 * a) * (1 - 2 * B / b) * (1 - L / Real.sqrt B)
  let ε := (D - d) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hs) (by norm_num)
  obtain ⟨t₀, ht₀, hlt, hlog⟩ := choose_log_interval hT hM hε
  filter_upwards [hf t₀ ht₀ hlt ε hε] with k hk
  obtain ⟨W, hW⟩ := hk
  by_contra! hd'
  apply no_log_drop (W := W) ht₀ hlt hlog
  intro t ht
  obtain ⟨hw, p, hp, hflow⟩ := hW t ht
  refine ⟨hw, p, hp, ?_⟩
  change t * p + D ≤ _ at hflow
  unfold ε at hflow ⊢
  linarith only [hflow, hd']

theorem choose_slope {w G v : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h : w < Real.sqrt (2 + 4 * G)) :
    ∃ a : ℝ, 0 < a ∧ a < (1 / 2 + G) / v ∧
      w / Real.sqrt v / Real.sqrt 2 < Real.sqrt (2 * a) := by
  have hw2 := (Real.lt_sqrt hw.le).mp h
  have low : w ^ 2 / (4 * v) < (1 / 2 + G) / v := by
    rw [show w ^ 2 / (4 * v) = (w ^ 2 / 4) / v by field_simp]
    apply div_lt_div_of_pos_right _ hv
    linarith only [hw2]
  obtain ⟨a, ha, ha'⟩ := exists_between low
  refine ⟨a, lt_trans (by positivity) ha, ha', ?_⟩
  rw [Real.lt_sqrt (by positivity), div_pow, div_pow, Real.sq_sqrt hv.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
    div_lt_iff₀ hv]
  linarith only [(div_lt_iff₀ (by positivity : 0 < 4 * v)).mp ha]

#print axioms entropyProfile_margin
#print axioms Condition.eventually_lower

end
end IntegerLatticeTiles

end
