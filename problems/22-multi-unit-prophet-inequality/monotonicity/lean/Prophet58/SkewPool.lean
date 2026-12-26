import Prophet58.SkewWeight
import Prophet58.BulkPool

/-! The charge is convex in the conditional selection probability.
Its pooled price is bounded by the mean of a polynomial square. -/
namespace Prophet58.Skew
noncomputable section
open Threshold
variable {k m : ℕ} {a h s : ℝ}

def fee (a h s p : ℝ) := 21/5*(1-a)*h^2*max 0 (p-(a+12/5*s))

theorem fee_nn (hb : a < 1) (h s p : ℝ) : 0 ≤ fee a h s p :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb.le))
    (sq_nonneg _)) (le_max_left _ _)

theorem tariff (hb : a < 1) (h p s : ℝ) :
    Tariff p (fee a h s) (fee a h s) 0 0 where
  allowance := le_rfl
  continuous := by unfold fee;fun_prop
  convex := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ u v hu hv e
    simp only [smul_eq_mul,fee]
    let t := a+12/5*s
    have f : max 0 (u*x+v*y-t) ≤ u*max 0 (x-t)+v*max 0 (y-t) := by
      refine max_le (add_nonneg (mul_nonneg hu (le_max_left _ _))
        (mul_nonneg hv (le_max_left _ _))) ?_
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (x-t)) hu,
        mul_le_mul_of_nonneg_left (le_max_right 0 (y-t)) hv,
        congrArg (fun z : ℝ => z*t) e]
    unfold t at f
    have b := sub_pos.mpr hb
    linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 21/5*(1-a)*h^2)]
  interior := by
    intro x _ _
    simp
  forced := by
    intro x _ _
    rw [zero_mul]
    exact fee_nn hb _ _ _

theorem major (hb : a < 1) (h p : ℝ) (hs : 0 < s) :
    fee a h s p ≤ (21/5*(1-a)*h^2*s/1800)*weight a s p := by
  have e : max 0 (p-(a+12/5*s)) = s*max 0 ((p-a)/s-12/5) := by
    rw [mul_max_of_nonneg _ _ hs.le,mul_zero,mul_sub,mul_div_cancel₀ _ hs.ne']
    congr 1
    ring
  have b := sub_pos.mpr hb
  rw [fee,e,weight]
  linarith only [mul_le_mul_of_nonneg_left (sixth ((p-a)/s))
    (by positivity : 0 ≤ 21/5*(1-a)*h^2*s)]

theorem pool_price (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hu : h ≤ 1/25) (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1) (hs : s=a*(1-a)*h) :
    aggregate k m (fee a h s) ≤ 357/10000*((1-a)*h) := by
  let N := (k:ℝ)+m+3
  have b := sub_pos.mpr hb
  have ps : 0 < s := by rw [hs];positivity
  let t := 21/5*(1-a)*h^2*s/1800
  have z : 0 ≤ t := by unfold t;positivity
  have u : supply k (m+1) (fee a h s) ≤ supply k (m+1) (t • weight a s) := by
    apply supply_mono
    · unfold fee;fun_prop
    · exact (show Continuous (weight a s) by unfold weight poly;fun_prop).const_smul t
    exact fun x _ => major hb h x ps
  rw [supply_mul,supplied,supplied] at u
  have r := price_bound (k:=k) (m:=m) (N:=N) rfl ha hb hh hu hk he hs
  refine u.trans ((mul_le_mul_of_nonneg_left r z).trans_eq ?_)
  have v : h*N*s=1 := by rw [hs];unfold N;linarith only [he]
  unfold t
  linear_combination (357/10000*((1-a)*h))*v

theorem pool (C : Calibration k m) (ha : 0 < a) (hb : a < 1)
    (hh : 0 < h) (hu : h ≤ 1/25) (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1) (hs : s=a*(1-a)*h) :
    sumFee (fee a h s) C.t ≤ 357/10000*((1-a)*h) := by
  have v := Bulk.positive_deficit C.valid
  rw [C.exact_deficit] at v
  have u : val (k+1) (k+m+3) ≤ 1 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by positivity : (0:ℝ) < k+1))
  have l : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L _ _)))
  have b := sub_pos.mpr hb
  have r := Prophet58.charge (tariff hb h C.p s) C.pool C.prices
  rw [zero_mul,zero_mul,add_zero,add_zero] at r
  exact r.trans ((mul_le_mul_of_nonneg_left (pool_price ha hb hh hu hk he hs) l).trans
    (mul_le_of_le_one_left (by positivity) u))

end
end Prophet58.Skew
