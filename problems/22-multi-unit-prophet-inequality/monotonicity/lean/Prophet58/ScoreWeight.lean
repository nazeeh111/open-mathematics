import Prophet58.ScoreTails

/-! From a bound on a beta excess to a lower bound on the
prophet functional at a dual optimizer. The dual reward at zero
may be positive, and the law infimum need not be attained. -/
namespace Prophet58.Score
noncomputable section
open Threshold Set
set_option maxHeartbeats 3000000

variable {k m : ℕ} {x K N E b c u r : ℝ} {f : ℝ → ℝ}

theorem delete (k m : ℕ) (cf : Continuous f) (hf : Monotone f) :
    ((k:ℝ)+m+2)*supply k (m+1) f ≤ ((k:ℝ)+m+3)*supply k m f := by
  let Y := f (((k:ℝ)+1)/((k:ℝ)+m+2))
  let N : ℝ := (k:ℝ)+m+2
  let K : ℝ := (k:ℝ)+1
  let M : ℝ := (m:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  have hm : 0 < M := by unfold M; positivity
  have en : N = M+K := by unfold N M K;ring
  let g := fun p : ℝ => (1-p)*f p
  have cg : Continuous (N • g) := continuous_const.mul
    ((continuous_const.sub continuous_id').mul cf)
  let a : ℝ → ℝ := M • f
  let b : ℝ → ℝ := fun _ => K*Y
  let c : ℝ → ℝ := (-(N*Y)) • (fun p : ℝ => p)
  have ca : Continuous a := continuous_const.mul cf
  have cb : Continuous b := continuous_const
  have cc : Continuous c := continuous_const.mul continuous_id'
  have t : supply k m (N • g) ≤ supply k m (a+b+c) := by
    apply supply_mono k m cg ((ca.add cb).add cc)
    intro p _
    change N*((1-p)*f p) ≤ M*f p+K*Y+(-(N*Y))*p
    have cmp : 0 ≤ (N*p-K)*(f p-Y) := by
      rcases le_total (K/N) p with v|v
      · exact mul_nonneg (sub_nonneg.mpr (by
          have u := (div_le_iff₀ hn).mp v
          linarith only [u])) (sub_nonneg.mpr (hf v))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by
          have u := (le_div_iff₀ hn).mp v
          linarith only [u])) (sub_nonpos.mpr (hf v))
    linarith only [cmp,congrArg (fun t => t*f p) en]
  have ab : Continuous (a+b) := ca.add cb
  rw [supply_mul,supply_add k m ab cc,supply_add k m ca cb] at t
  unfold a b c at t
  rw [supply_mul,supply_const,supply_mul,linear] at t
  apply le_of_mul_le_mul_left _ hm
  have v := reweight k m f
  unfold g K N M at t
  unfold M
  have l := mul_le_mul_of_nonneg_left t (show 0 ≤ (k:ℝ)+m+3 by positivity)
  linarith only [l,congrArg (fun z : ℝ => ((k:ℝ)+m+2)*z) v]

theorem excess_identity (k m : ℕ) (x : ℝ) :
    supply k m (fun q => min q x) + supply k m (tail x) = (k:ℝ)+1 := by
  rw [←supply_add k m (f:=fun q => min q x) (by fun_prop) (tail_cont x)]
  have e : (fun q => min q x) + tail x = fun q => q := by
    funext q
    simp only [Pi.add_apply,tail]
    rcases le_total q x with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [e,linear]

theorem lower_prophet (A : Maximizer k m) (hx : x ∈ unit) :
    (((k:ℝ)+1)-supply k m (tail x))*A.f x ≤ x*supply k m A.f := by
  let g : ℝ → ℝ := fun q => min q x
  have h := supply_mono k m (f:=(A.f x) • g) (g:=x • A.f)
    (show Continuous _ from continuous_const.mul (show Continuous g by unfold g;fun_prop))
    (show Continuous _ from continuous_const.mul A.cont) (by
      intro q hq
      change A.f x*min q x ≤ x*A.f q
      rcases le_total q x with u|u
      · rw [min_eq_left u,mul_comm]
        exact from_zero A hq.1 u
      · rw [min_eq_right u,mul_comm]
        exact mul_le_mul_of_nonneg_left (A.mono u) hx.1)
  rw [supply_mul,supply_mul] at h
  unfold g at h
  linarith only [h,congrArg (fun z : ℝ => z*A.f x) (excess_identity k m x)]

theorem mass_linear (A : Maximizer k m) :
    ((k:ℝ)+1)*A.f 1 ≤ supply k m A.f := by
  have u := supply_mono k m (f:=(A.f 1) • (fun q : ℝ => q))
    (show Continuous _ from continuous_const.mul continuous_id') A.cont (by
      intro p hp
      change A.f 1*p ≤ A.f p
      simpa only [mul_comm p (A.f 1),one_mul] using from_zero A hp.1 hp.2)
  rw [supply_mul,linear] at u
  rwa [mul_comm ((k:ℝ)+1)]

/-- x is three times the mean. E is an upper bound for the total
excess of the beta quantity over x. c is a lower bound for the loss.
u bounds the longer-horizon value. -/
theorem lower_sparse (A : Maximizer k m)
    (hx : x ∈ Ioc (0:ℝ) 1)
    (hk : K=(k:ℝ)+1) (hn : N=(k:ℝ)+m+2)
    (hxk : N*x=3*K) (hv : r=val (k+1) (k+m+2))
    (hs : supply k m (tail x) ≤ E)
    (hc : c ≤ K*(1-r)) (hu : r ≤ u)
    (hp : 0 < c) (he : 0 ≤ E) (hke : E ≤ K)
    (target : 3*b*K*c ≤ (K-E)*(c-u*E)) :
    b*N*A.f 1 ≤ supply k m A.f := by
  have k0 : 0 < K := by rw [hk];positivity
  have y := (good A).pos
  have rx := (value_interval k m).1
  rw [←hv] at rx
  have a := tail_bound A hx (by rw [←hn,←hk,hxk];linarith only [k0]) hv
  rw [←hk] at a
  have w : (c-u*E)*A.f 1 ≤ c*A.f x := by
    have t := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (A.mono hx.2))
    have v := mul_le_mul_of_nonneg_left hs (mul_nonneg rx.le y.le)
    linarith only [t,a,v,mul_le_mul_of_nonneg_right hu (mul_nonneg y.le he)]
  have l := lower_prophet A (Ioc_subset_Icc_self hx)
  rw [←hk] at l
  have nn : 0 ≤ A.f x := A.nn.trans (A.mono hx.1.le)
  have low : (K-E)*A.f x ≤ x*supply k m A.f := by
    linarith only [l,mul_le_mul_of_nonneg_right hs nn]
  apply le_of_mul_le_mul_left _ (mul_pos hp hx.1)
  linarith only [mul_le_mul_of_nonneg_right target y.le,
    mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hke),
    mul_le_mul_of_nonneg_left low hp.le,
    congrArg (fun z : ℝ => z*b*c*A.f 1) hxk]

end
end Prophet58.Score
