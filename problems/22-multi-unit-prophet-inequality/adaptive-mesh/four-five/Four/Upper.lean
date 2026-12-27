import Prophet58.Empirical
import Prophet58.Seed

/-!
A five-draw upper certificate at two slots. The four-point law is
ordinary, sampled independently at every step. Both expectations are
computed exactly for the same law before taking the infimum.
-/
namespace Prophet58.FourFive
noncomputable section
open MeasureTheory Set Threshold IID
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def prize (i : ℕ) : ℝ :=
  if i = 0 then 35 else if i < 5 then 7 else if i < 12 then 5 else 0

theorem expectation (f : ℝ → ℝ) :
    (∫ x, f x ∂initial prize 20 20) = (8*f 0+7*f 5+4*f 7+f 35)/20 := by
  rw [initial_eval]
  norm_num [Finset.sum_range_succ,prize]
  ring

def offers : Law where
  μ := initial prize 20 20
  prob := ⟨by rw [initial_mass]; norm_num⟩
  nn := initial_nn _ _ _ (by intro i; unfold prize; split_ifs <;> norm_num)
  finite := initial_int _ _ _ _
  positive := by rw [expectation]; norm_num

theorem mean_eq : mean offers = 49/10 := by
  change (∫ x, x ∂initial prize 20 20) = _
  rw [expectation]
  norm_num

theorem update (n k : ℕ) :
    online offers (n+1) (k+1) =
    let A := online offers n k
    let B := online offers n (k+1)
    (8*max A B+7*max (5+A) B+4*max (7+A) B+max (35+A) B)/20 := by
  rw [online]
  simpa only [zero_add] using expectation
    (fun x => max (x+online offers n k) (online offers n (k+1)))

theorem best : online offers 5 2 = 1347689/80000 := by
  have a : online offers 1 1 = 49/10 := by
    rw [online_full _ _ _ le_rfl,mean_eq]; norm_num
  have b : online offers 2 1 = 343/50 := by
    rw [update 1 0,a,show online offers 1 0 = 0 by rfl]
    norm_num [max_def]
  have c : online offers 3 1 = 1659/200 := by
    rw [update 2 0,b,show online offers 2 0 = 0 by rfl]
    norm_num [max_def]
  have d : online offers 4 1 = 38521/4000 := by
    rw [update 3 0,c,show online offers 3 0 = 0 by rfl]
    norm_num [max_def]
  have e : online offers 3 2 = 1617/125 := by
    rw [update 2 1,b,online_full _ 2 2 le_rfl,mean_eq]
    norm_num [max_def]
  have f : online offers 4 2 = 75257/5000 := by
    rw [update 3 1,c,e]
    norm_num [max_def]
  rw [update 4 1,d,f]
  norm_num [max_def]

/-- At each reward level the probability of exceeding it is just the
average of the four terms, with multiplicity. -/
theorem probability (t : ℝ) :
    freq offers t = (8*(if t < 0 then 1 else 0)+7*(if t < 5 then 1 else 0)+
      4*(if t < 7 then 1 else 0)+(if t < 35 then 1 else 0))/20 := by
  change (initial prize 20 20).real (Ioi t) = _
  rw [← integral_indicator_one measurableSet_Ioi,expectation]
  simp only [indicator,Pi.one_apply,mem_Ioi]

def below (a t : ℝ) : ℝ := if t < a then 1 else 0

theorem width (a : ℝ) (ha : 0 ≤ a) :
    Integrable (below a) heights ∧ (∫ t, below a t ∂heights) = a := by
  have eq : below a = tail offers (fun _ => a) := by
    funext t
    by_cases h : t < a <;> simp [below,tail,h]
  have v : (0 : ℝ → ℝ) ≤ᵐ[offers.μ] (fun _ => a) :=
    Filter.Eventually.of_forall (fun _ => ha)
  have h : Integrable (fun _ : ℝ => a) offers.μ := integrable_const _
  rw [eq,tail_integral h v,integral_const,measureReal_univ_eq_one,one_smul]
  exact ⟨tail_integrable h v,rfl⟩

theorem hindsight : prophet offers 5 2 = 29984143/1600000 := by
  obtain ⟨a,ha⟩ := width 5 (by norm_num)
  obtain ⟨b,hb⟩ := width 7 (by norm_num)
  obtain ⟨c,hc⟩ := width 35 (by norm_num)
  let A : ℝ := 2473079/3200000
  let B : ℝ := 2819428/3200000
  let C : ℝ := 796197/3200000
  have e : (fun t => Beta.capped (freq offers t) 5 2) =ᵐ[heights]
      (fun t => A*below 5 t+B*below 7 t+C*below 35 t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    change 0 < t at ht
    have zero := not_lt.mpr ht.le
    rw [probability]
    by_cases v : t < 5
    · have w : t < 7 := by linarith
      have z : t < 35 := by linarith
      norm_num [zero,v,w,z,Beta.capped,below,A,B,C]
    by_cases w : t < 7
    · have z : t < 35 := by linarith
      norm_num [zero,v,w,z,Beta.capped,below,A,B,C]
    by_cases z : t < 35 <;> norm_num [zero,v,w,z,Beta.capped,below,A,B,C]
  have ab : Integrable (fun t => A*below 5 t+B*below 7 t) heights :=
    (a.const_mul A).add (b.const_mul B)
  rw [prophet,integral_congr_ae e,integral_add ab (c.const_mul C),
      integral_add (a.const_mul A) (b.const_mul B),integral_const_mul,
      integral_const_mul,integral_const_mul,ha,hb,hc]
  norm_num [A,B,C]

theorem five : ratioInf 2 5 ≤ 3850540/4283449 := by
  rw [original (by decide : 2 ≤ 5)]
  refine (val_upper offers 4 1).trans ?_
  rw [best,hindsight]
  norm_num

end
end Prophet58.FourFive
