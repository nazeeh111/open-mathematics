import Prophet58.BulkLocal
import Prophet58.BulkClock
import Prophet58.Calibrated

/-! At each history choose the conditional probability of reaching the
forced boundary without clipping. The centered state telescopes against
this probability. -/
namespace Prophet58.Bulk
noncomputable section
open Real

def potential (I : ℝ → ℝ) (m b : ℕ) (h y p : ℝ) :=
  h*(y-b)*p+pad h (clock m y) (I p)

variable {I : ℝ → ℝ} {m b : ℕ} {a h y p w z x t cap : ℝ} {T : Tree}

theorem step_bound (hc : Profile I) (ha : 0 ≤ a) (hh : 0 < h)
    (hm : 1/(m+2:ℝ) = a*h^2) (hp : 0 < p) (hb : p < 1)
    (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) (hz : z=feedback m w)
    (hy : y=req p w z) (hy' : y ≤ (m:ℝ)+2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (b : ℕ) :
    mix p (potential I m (b+1) h w x) (potential I m b h z t) ≤
      potential I m (b+1) h y (mix p x t)+charge a h p := by
  let g := 1+z-w
  obtain ⟨d,hd,ew,ez⟩ := Pair.chart _ hw hu
  have ez' : z = passMass m d := hz.trans ez
  have g0 : 0 ≤ g ∧ g ≤ 1 := by
    unfold g
    rw [ew,ez']
    exact jump_range m hd
  have z0 : 0 ≤ z ∧ z ≤ (m:ℝ)+2 := by
    have r := pass_range m hd
    rw [ez']
    exact ⟨r.1,r.2.trans (by linarith)⟩
  have e : y-w=(1-p)*g := by rw [hy,req_left]; unfold g; ring
  have f : y-z=1-p*g := by rw [hy,req_right]; unfold g; ring
  have u : w ≤ y := sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hb.le) g0.1).trans e.ge)
  have v : z ≤ y := sub_nonneg.mp
    ((sub_nonneg.mpr (mul_le_one₀ hb.le g0.1 g0.2)).trans f.ge)
  have up : y ≤ w+1 := by
    linarith only [e,mul_le_of_le_one_left g0.1 (by linarith only [hp] : 1-p ≤ 1),g0.2]
  have c := clock_step u up hw hu
  have r := clock_step v up hw hu
  rw [← hz,← mul_one_div (y-w),hm,e] at c
  rw [← hz,← mul_one_div (y-z),hm,f] at r
  have a₁ := (by norm_num : (0:ℝ) < 1/2500).trans_le (clock_min hw hu)
  have a₂ := (by norm_num : (0:ℝ) < 1/2500).trans_le (clock_min z0.1 z0.2)
  have j := combine hc hp.le hb.le ha hh.le g0.1 g0.2 (clock_min (hw.trans u) hy')
    a₁ a₂ hx hx' ht ht' c r
  simp only [potential,mix,Nat.cast_succ] at j ⊢
  have ey : y=w+(1-p)*g := by linarith only [e]
  have zz : z=w+g-1 := by unfold g;ring
  have cent : p*(h*(w-((b:ℝ)+1))*x)+(1-p)*(h*(z-b)*t) =
      h*(y-((b:ℝ)+1))*(p*x+(1-p)*t)+p*(1-p)*h*g*(t-x) := by
    rw [ey,zz]
    ring
  linarith only [j,cent]

theorem no_gain (hc : Profile I) (m b : ℕ) (hh : 0 < h)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    0 ≤ potential I m b h y 0 := by
  rw [potential,mul_zero,zero_add]
  exact pad_nn hh.le (clock_min hy hu) (hc.range le_rfl zero_le_one).1.le

theorem walk (hc : Profile I) (ha : 0 ≤ a) (hh : 0 < h)
    (hm : 1/(m+2:ℝ) = a*h^2)
    (v : Valid (m+2) cap (feedback m) b y T) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      h*cost y T ≤ potential I m b h y p+sumFee (charge a h) T := by
  induction v with
  | @full b y _ hy hu =>
    refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [cost,mul_zero,sumFee,add_zero]
    exact no_gain hc m b hh hy hu
  | @forced y j c hy hu =>
    refine ⟨1,zero_le_one,le_rfl,?_⟩
    rw [cost,sumFee,add_zero,potential,Nat.cast_zero,sub_zero,mul_one]
    exact le_add_of_nonneg_right (pad_nn hh.le (clock_min hy hu)
      (hc.range zero_le_one le_rfl).1.le)
  | @step b y p w s r hy hy' hp hc' hb hf rule vl vr il ir =>
    rcases rule with e | ⟨_,e,f⟩
    · obtain ⟨x,hx,hx',ix⟩ := il
      obtain ⟨t,ht,ht',it⟩ := ir
      have u := mix_mono hp.le hb.le hx ht
      have z := mix_mono hp.le hb.le hx' ht'
      rw [common_mix] at u z
      refine ⟨mix p x t,u,z,?_⟩
      have q := step_bound hc ha hh hm hp hb vl.range.1 vl.range.2 rfl e hy' hx hx' ht ht' b
      have j := mix_mono hp.le hb.le ix it
      rw [cost,sumFee]
      unfold mix at *
      linarith only [q,j]
    · refine ⟨0,le_rfl,zero_le_one,?_⟩
      have ls := sum_nonneg vl (g := charge a h) (fun _ _ _ => charge_nonneg _ _ _)
      have it := sum_nonneg vr (g := charge a h) (fun _ _ _ => charge_nonneg _ _ _)
      simp only [cost,zero_cost vl e,zero_cost vr f,mul_zero,sumFee,mix,add_zero]
      exact add_nonneg (no_gain hc m _ hh hy hy') (add_nonneg (charge_nonneg _ _ _)
        (add_nonneg (mul_nonneg hp.le ls) (mul_nonneg (sub_nonneg.mpr hb.le) it)))

theorem root_bound (hc : Profile I) {k : ℕ} (C : Calibration k m)
    (ha : 0 ≤ a) (hh : 0 < h) (hm : 1/(m+2:ℝ)=a*h^2)
    (hu : 10^8 ≤ (m:ℝ)+2) :
    h*cost (m+2) C.t ≤ 361/2500 + 48/5*h + sumFee (charge a h) C.t := by
  obtain ⟨p,hp,hb,v⟩ := walk hc ha hh hm C.valid
  have e := clock_max hu
  have b : √(clock m (m+2:ℝ)) ≤ 361/1000 := (sqrt_le_iff.mpr ⟨by norm_num,e⟩)
  have s := mul_le_mul b (hc.range hp hb).2 (hc.range hp hb).1.le (by norm_num)
  have r : log (2500*clock m (m+2:ℝ)) ≤ 6 := by
    have nn := clock_min (by positivity : (0:ℝ) ≤ m+2) le_rfl
    rw [log_le_iff_le_exp (by linarith only [nn])]
    have t := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 6 by norm_num) 11
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith only [e,t]
  rw [potential,pad] at v
  push_cast at v
  linarith only [v,s,mul_le_mul_of_nonneg_left r hh.le]

end
end Prophet58.Bulk
