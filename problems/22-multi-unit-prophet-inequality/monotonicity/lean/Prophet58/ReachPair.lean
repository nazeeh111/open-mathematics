import Prophet58.PairTail

/-! Charge a single convex function to all the labels. At a forced visit
the same function pays for time, less a multiple of the deficit. -/
namespace Prophet58.Reach
noncomputable section
open MeasureTheory Set Real Pair

theorem tangent {N : ℝ} (hn : 256 ≤ N) (x : ℝ) :
    644/1000 ≤ fee N x + 655/1000*(1-x) := by
  have h := legendre (u := N*x) (show (0:ℝ) ≤ 655/1000 by norm_num)
  unfold conj at h
  rw [fee,← sub_le_iff_le_add,le_div_iff₀ (by linarith : 0 < N)]
  linarith only [h,hn]

theorem label_charge {N : ℝ} (hn : 0 < N) (P : Label) :
    fee N P.rate ≤ P.avg (fee N) :=
  (major (p := 1) hn).map_integral_le (fee_cont hn).continuousOn isClosed_Icc
    (f := fun x => x) P.support (P.finite continuous_id) (P.finite (fee_cont hn))

theorem charged {m : ℕ} {A : Functional} {t : Tree} (h : Allocated m t A)
    {N : ℝ} (hn : 256 ≤ N) :
    sumFee (fee N) t + 644/1000*forced t ≤ A (fee N) + 655/1000*deficit t := by
  have hn' : 0 < N := by linarith only [hn]
  induction h with
  | full => simp [sumFee,forced,deficit]
  | forced j P hj =>
    have b := (tangent hn P.rate).trans (add_le_add (label_charge hn' P) le_rfl)
    simp only [sumFee,forced,deficit]
    linarith only [mul_le_mul_of_nonneg_left b hj]
  | step P d hd hd' s r l u =>
    have a := label_charge hn' P
    have b := mix_mono (rate_range P).1 (rate_range P).2 l u
    rw [sumFee,forced,deficit,join]
    unfold mix at *
    linarith only [a,b]

theorem pool_bound {m : ℕ} (hm : 252 ≤ m) :
    val (1+1) (1+m+3) * aggregate 1 m (fee (horizon m)) ≤ 895/10000 := by
  rw [← Threshold.supplied]
  have hn := pos m
  let p := 23/10/horizon m
  have mp : horizon m*p = 23/10 := mul_div_cancel₀ _ hn.ne'
  have p0 : 0 ≤ p := by unfold p; positivity
  have p1 : p ≤ 1 := by
    rw [show p=23/10/horizon m by rfl,div_le_iff₀ hn,horizon]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have a := small_power (N := m+4) p1 (by push_cast;exact mp)
  have b := bracket_fee hn mp
  have g : Threshold.supply 1 (m+1) (fee (horizon m)) ≤ 1003/10000*(106/100) := by
    rw [show fee (horizon m) = (horizon m/10) • squared p from fee_eq hn,
      Threshold.supply_mul,second_hinge _ p0 p1,Nat.cast_succ]
    rw [show (m:ℝ)+1+4=horizon m+1 by unfold horizon;ring,mul_left_comm]
    exact mul_le_mul a b
      (by have t := sub_nonneg.mpr p1; positivity) (by norm_num)
  have v := rate_bound m hm
  have d := (mul_le_mul_of_nonneg_left g v.1).trans
    (mul_le_mul_of_nonneg_right v.2 (by norm_num))
  exact d.trans (by norm_num)

theorem pair_surplus {m : ℕ} (hm : 252 ≤ m) (C : Calibration 1 m) :
    36/10000 < deficit C.t-cost (m+2) C.t := by
  have h : 256 ≤ horizon m := by
    unfold horizon
    linarith only [show (252:ℝ) ≤ m by exact_mod_cast hm]
  have b := charged C.allocated h
  rw [C.pool _ (fee_cont (pos m))] at b
  have e := net_bound hm C
  have u := C.exact_deficit
  unfold net at e
  norm_num at u
  linarith only [e,b,pool_bound hm,u,loss m hm]

theorem pair_scaled {m : ℕ} (hm : 252 ≤ m) (C : Calibration 1 m) :
    scale 1 m / 400 < deficit C.t - cost (m+2) C.t := by
  have d : scale 1 m ≤ 36/25 := by
    rw [scale,sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact lt_of_le_of_lt (by linarith only [d]) (pair_surplus hm C)

end
end Prophet58.Reach
