import Prophet58.HeatBill

/-! Backward induction on the true calibrated history tree.
A clipped transition has both descendant costs equal to zero. -/
namespace Prophet58.Heat
noncomputable section
open Real

def potential (m b : ℕ) (a h y : ℝ) :=
  call (√(level m a h y)) (h*(y-b)) + reserve h (a*mult a h) (level m a h y)

variable {m b : ℕ} {a h s p cap y w z : ℝ} {T : Tree}

theorem obstacle (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/50)
    (hy : 0 ≤ y) (hy' : y ≤ (m:ℝ)+2) (b : ℕ) :
    0 ≤ potential m b a h y ∧ h*(y-b) ≤ potential m b a h y := by
  have pos := (by norm_num : (0:ℝ)<1).trans_le (mult_bounds ha hb hh hu).1
  have low := level_low pos.le hy hy'
  have v := reserve_nn hh (mul_pos ha pos).le low
  have pr := sqrt_pos.mpr ((by norm_num : (0:ℝ)<1/324).trans_le low)
  have l := terminal pr (h*(y-b)) (u := 0) ⟨le_rfl,zero_le_one⟩
  have r := terminal pr (h*(y-b)) (u := 1) ⟨zero_le_one,le_rfl⟩
  rw [mul_zero] at l
  rw [mul_one] at r
  exact ⟨le_add_of_le_of_nonneg l v,le_add_of_le_of_nonneg r v⟩

theorem step (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/50)
    (hm : 1/(m+2:ℝ)=a*h^2) (hs : s=a*(1-a)*h)
    (hp : 0 < p) (hq : p < 1)
    (hw : 0 ≤ w) (hw' : w ≤ (m:ℝ)+2) (hz : z=feedback m w)
    (hy : y=req p w z) (hy' : y ≤ (m:ℝ)+2) (b : ℕ) :
    mix p (potential m (b+1) a h w) (potential m b a h z) ≤
      potential m (b+1) a h y + fee a h s p := by
  let g := 1+z-w
  obtain ⟨d,hd,ew,ez⟩ := Pair.chart _ hw hw'
  have ez' := hz.trans ez
  have g0 : 0 ≤ g ∧ g ≤ 1 := by
    unfold g
    rw [ew,ez']
    exact Bulk.jump_range m hd
  have z0 : 0 ≤ z ∧ z ≤ (m:ℝ)+2 := by
    have r := pass_range m hd
    rw [ez']
    exact ⟨r.1,r.2.trans (by linarith)⟩
  have e : y-w=(1-p)*g := by rw [hy,req_left];unfold g;ring
  have f : y-z=1-p*g := by rw [hy,req_right];unfold g;ring
  have u : w ≤ y := sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hq.le) g0.1).trans e.ge)
  have v : z ≤ y := sub_nonneg.mp
    ((sub_nonneg.mpr (mul_le_one₀ hq.le g0.1 g0.2)).trans f.ge)
  have up : y ≤ w+1 := by
    linarith only [e,mul_le_of_le_one_left g0.1 (by linarith only [hp] : 1-p ≤ 1),g0.2]
  have q := zero_le_one.trans (mult_bounds ha hb hh hu).1
  have c := level_step q hm u up hw hw'
  have r := level_step q hm v up hw hw'
  rw [← hz,e] at c
  rw [← hz,f] at r
  let x := h*(y-((b:ℝ)+1))
  have l := local_comparison (level_low q (hw.trans u) hy') hp hq g0.1 g0.2 ha hb
    hh hu hs rfl (level_low q hw hw') (le_sub_comm.mp c)
    (level_low q z0.1 z0.2) (le_sub_comm.mp r) x
  have l₁ : x+ds p (h*g)=h*(w-((b:ℝ)+1)) := by
    unfold x ds
    linarith only [congrArg (fun u => h*u) e]
  have l₂ : x+dr p (h*g)=h*(z-b) := by
    unfold x dr
    linarith only [congrArg (fun u => h*u) f]
  rw [l₁,l₂] at l
  simpa only [potential,Nat.cast_succ,x] using l

theorem walk (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/50)
    (hm : 1/(m+2:ℝ)=a*h^2) (hs : s=a*(1-a)*h)
    (v : Valid (m+2) cap (feedback m) b y T) :
    h*cost y T ≤ potential m b a h y+sumFee (fee a h s) T := by
  induction v with
  | @full b y _ hy hy' =>
    rw [cost,mul_zero,sumFee,add_zero]
    exact (obstacle ha hb hh hu hy hy' b).1
  | @forced y j c hy hy' =>
    rw [cost,sumFee,add_zero]
    simpa only [Nat.cast_zero,sub_zero] using (obstacle ha hb hh hu hy hy' 0).2
  | @step b y p w l r hy hy' hp hc hq hf rule vl vr il ir =>
    rcases rule with e|⟨_,e,f⟩
    · have t := step ha hb hh hu hm hs hp hq vl.range.1 vl.range.2 rfl e hy' b
      have j := mix_mono hp.le hq.le il ir
      rw [cost,sumFee]
      unfold mix at t j ⊢
      linarith only [j,t]
    · have ls := sum_nonneg vl (g := fee a h s) (fun _ _ _ => fee_nn hb _ _ _)
      have rs := sum_nonneg vr (g := fee a h s) (fun _ _ _ => fee_nn hb _ _ _)
      simp only [cost,zero_cost vl e,zero_cost vr f,mul_zero,sumFee,mix,add_zero]
      exact add_nonneg (obstacle ha hb hh hu hy hy' _).1 (add_nonneg (fee_nn hb _ _ _)
        (add_nonneg (mul_nonneg hp.le ls) (mul_nonneg (sub_nonneg.mpr hq.le) rs)))

end
end Prophet58.Heat
