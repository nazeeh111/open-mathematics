import Prophet58.BulkIntegral

/-! A decreasing clock along the two successors of a live state.
Evaluating the primitive one unit back bounds both possible moves. -/
namespace Prophet58.Bulk
noncomputable section
open Set Real

def rootAt (m : ℕ) (x : ℝ) := (x/(m+2:ℝ)) ^ (((m+1:ℕ):ℝ)⁻¹)
def integral (m : ℕ) (x : ℝ) := area m (rootAt m x)
def clock (m : ℕ) (x : ℝ) :=
  1/2500 + min 1 x/((m:ℝ)+2) + integral m (max 0 (x-1))

variable {m : ℕ} {x y w : ℝ}

theorem inverse (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    rootAt m (takeMass m v) = v := by
  rw [rootAt,takeMass,mul_div_cancel_left₀ _ (by positivity),
    Real.pow_rpow_inv_natCast hv (by omega)]

theorem take_inc (m : ℕ) {u v : ℝ} (hv : 0 ≤ v)
    (h : takeMass m u ≤ takeMass m v) : u ≤ v := by
  by_contra! e
  exact (not_lt.mpr h) (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ e hv (by omega : m+1 ≠ 0)) (by positivity))

theorem integral_step (hx : 0 ≤ x) (hxy : x ≤ y) (hyw : y ≤ w) (hw : w ≤ (m:ℝ)+2) :
    (y-x)/((m:ℝ)+2)*(1+feedback m w-w)^2 ≤ integral m y - integral m x := by
  obtain ⟨s,hs,ew,fw⟩ := Pair.chart _ ((hx.trans hxy).trans hyw) hw
  obtain ⟨v,hv,ey,_⟩ := Pair.chart _ (hx.trans hxy) (hyw.trans hw)
  obtain ⟨u,hu,ex,_⟩ := Pair.chart _ hx (hxy.trans (hyw.trans hw))
  change w=takeMass m s at ew
  change y=takeMass m v at ey
  change x=takeMass m u at ex
  rw [ex,ey] at hxy
  rw [ey,ew] at hyw
  have r := area_change m hu.1 (take_inc m hv.1 hxy)
    (take_inc m hs.1 hyw) hs.2
  rw [integral,integral,fw,ew,ey,ex,inverse m hv.1,inverse m hu.1]
  rw [show (takeMass m v-takeMass m u)/((m:ℝ)+2)=v^(m+1)-u^(m+1) by
    unfold takeMass
    rw [← mul_sub,mul_div_cancel_left₀ _ (by positivity)]]
  exact r

theorem integral_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (m:ℝ)+2) :
    integral m x ≤ integral m y :=
  sub_nonneg.mp ((mul_nonneg (div_nonneg (sub_nonneg.mpr hxy) (by positivity))
    (sq_nonneg _)).trans (integral_step hx hxy le_rfl hy))

theorem integral_zero (m : ℕ) : integral m 0 = 0 := by
  have e := inverse m (le_refl (0:ℝ))
  simp [takeMass] at e
  rw [integral,e,area_zero]

theorem integral_full (m : ℕ) : integral m (m+2:ℝ) = area m 1 := by
  have e := inverse m zero_le_one
  simp [takeMass] at e
  rw [integral,e]

theorem clock_min (hx : 0 ≤ x) (hu : x ≤ (m:ℝ)+2) : 1/2500 ≤ clock m x := by
  have a : max 0 (x-1) ≤ (m:ℝ)+2 := max_le (by positivity) (by linarith only [hu])
  have b := integral_mono le_rfl (le_max_left _ _) a
  rw [integral_zero] at b
  unfold clock
  exact (le_add_of_nonneg_right (div_nonneg (le_min zero_le_one hx)
    (by positivity))).trans (le_add_of_nonneg_right b)

theorem clock_max (hm : 10^8 ≤ (m:ℝ)+2) : clock m (m+2:ℝ) ≤ (361/1000:ℝ)^2 := by
  have a : max 0 ((m:ℝ)+2-1) ≤ (m:ℝ)+2 := max_le (by positivity) (by linarith)
  have e := integral_mono (le_max_left _ _) a le_rfl
  rw [integral_full] at e
  rw [clock,min_eq_left (by linarith only [hm] : (1:ℝ) ≤ m+2)]
  have b := one_div_le_one_div_of_le (by norm_num) hm
  linarith only [b,e,area_le m]

theorem clock_step (hxy : x ≤ y) (hy : y ≤ w+1)
    (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    (y-x)/((m:ℝ)+2)*(1+feedback m w-w)^2 ≤ clock m y - clock m x := by
  let f (t : ℝ) := max 0 (t-1)
  have a : f x ≤ f y := max_le_max le_rfl (sub_le_sub_right hxy 1)
  have r := integral_step (le_max_left 0 (x-1)) a
    (max_le hw (by linarith only [hy]) : f y ≤ w) hu
  have e (t : ℝ) : t = min 1 t + f t := by
    unfold f
    rcases le_total 1 t with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonneg.mpr l)]
      ring
    rw [min_eq_right l,max_eq_left (sub_nonpos.mpr l),add_zero]
  obtain ⟨s,hs,ew,fw⟩ := Pair.chart _ hw hu
  have g : (1+feedback m w-w)^2 ≤ 1 := by
    rw [fw,ew]
    exact pow_le_one₀ (jump_range m hs).1 (jump_range m hs).2
  have q := mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr
    (min_le_min (le_refl 1) hxy)) (by positivity : (0:ℝ) ≤ m+2)) g
  have eq : y-x = min 1 y-min 1 x + (f y-f x) := by linarith only [e x,e y]
  rw [eq,add_div,add_mul,clock,clock]
  unfold f at r ⊢
  rw [sub_div] at q ⊢
  linarith only [r,q]

end
end Prophet58.Bulk
