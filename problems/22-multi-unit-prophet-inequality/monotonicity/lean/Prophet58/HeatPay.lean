import Prophet58.HeatMoments
import Prophet58.HeatPrice

/-! The unconditional cost of the excess above the three-scale
threshold under calibration. -/
namespace Prophet58.Heat
noncomputable section
variable {k m : ℕ} {a h s : ℝ}

theorem price_bound (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hu : h ≤ 1/50) (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1) (hs : s=a*(1-a)*h) :
    aggregate k m (price a h s) ≤ 49/1000*((1-a)*h) := by
  let N := (k:ℝ)+m+3
  have b := sub_pos.mpr hb
  have ps : 0 < s := by rw [hs];positivity
  have t : N*s^2=a*(1-a) := by
    rw [hs]
    unfold N
    linear_combination (a*(1-a))*he
  have f := fourth_central (k := k) (m := m) (N := N) rfl ha hb hk t he hh hu
  change aggregate k m ((rateFee a h/(256*s^3)) • (fun x : ℝ => (x-a)^4)) ≤ _
  rw [← Threshold.supplied,Threshold.supply_mul,Threshold.supplied]
  refine (mul_le_mul_of_nonneg_left f
    (by unfold rateFee;positivity : 0 ≤ rateFee a h/(256*s^3))).trans ?_
  have v : h*N*s=1 := by rw [hs];unfold N;linarith only [he]
  have eq : rateFee a h/(256*s^3)*(301/100*N*s^4) =
      (83/20*301/100/256)*((1-a)*h)*(h*N*s) := by
    unfold rateFee
    field_simp
    ring
  rw [eq,v,mul_one]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem pool (C : Calibration k m) (ha : 0 < a) (hb : a < 1)
    (hh : 0 < h) (hu : h ≤ 1/50) (hk : ((k:ℝ)+m+3)*a=k+1)
    (he : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1) (hs : s=a*(1-a)*h) :
    sumFee (fee a h s) C.t ≤ 49/1000*((1-a)*h) := by
  have v := Bulk.positive_deficit C.valid
  rw [C.exact_deficit] at v
  have u : val (k+1) (k+m+3) ≤ 1 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by positivity : (0:ℝ) < k+1))
  have l : 0 ≤ val (k+1) (k+m+3) :=
    val_lower (fun L => div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L _ _)))
  have b := sub_pos.mpr hb
  have r := Prophet58.charge (tariff hb h C.p
    (show 0 < s by rw [hs];positivity)) C.pool C.prices
  rw [zero_mul,zero_mul,add_zero,add_zero] at r
  exact r.trans ((mul_le_mul_of_nonneg_left (price_bound ha hb hh hu hk he hs) l).trans
    (mul_le_of_le_one_left (by positivity) u))

end
end Prophet58.Heat
