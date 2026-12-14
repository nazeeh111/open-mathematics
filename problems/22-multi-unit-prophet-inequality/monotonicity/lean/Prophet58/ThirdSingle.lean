import Prophet58.ThirdCost

/-! A stronger last-step estimate when only one slot is available. -/
namespace Prophet58.Third
noncomputable section

theorem strict_g {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 109/100) :
    0 < 1+feedback 1 w-w := by
  obtain ⟨t,ht,e,f⟩ := chart hw (hu.trans (by norm_num))
  rw [f,e,show 1+2*t^3-3*t^2 = (1-t)^2*(1+2*t) by ring]
  have a : t < 1 := by nlinarith only [e,hu,ht.1]
  have h := ht.1
  have d := sub_pos.mpr a
  positivity

theorem last_payment {w y p : ℝ} (hw : 0 ≤ w) (hw' : w ≤ y) (hy : y ≤ 109/100)
    (e : y = req p w (feedback 1 w)) (hf : 0 ≤ feedback 1 w) :
    (1-p)*feedback 1 w ≤ 175/1000 := by
  have u := hw'.trans hy
  have t := last_check hw (u.trans (by norm_num))
  have b := mul_le_mul_of_nonneg_right (sub_le_sub hy (le_refl w)) hf
  have h := congrArg (fun z => (z-w)*feedback 1 w) e
  dsimp only [req,mix] at h
  apply le_of_mul_le_mul_right _ (strict_g hw u)
  linarith only [t,b,h]

theorem zero_slot {s : Tree} {b : ℕ} (y : ℝ) (f : Fits 0 b s) : cost y s = 0 := by
  cases f
  rfl

theorem one_slot {b : ℕ} {cap y : ℝ} {t : Tree}
    (h : Valid 3 cap (feedback 1) b y t) (fit : Fits 1 b t) :
    (b=0 → cost y t ≤ y) ∧
    (b=1 → y ≤ 109/100 → cost y t ≤ 175/1000) ∧
    (b=2 → y ≤ 2 → cost y t ≤ 175/1000) ∧
    (b=3 → cost y t ≤ 175/1000) := by
  induction h with
  | full => cases fit
  | forced => simp [cost]
  | @step b y p w s r hy hy' hp _ hu hf rule l v _ hr =>
    cases fit with
    | step _ _ _ hs hright =>
      have u := hr hright
      rw [cost,zero_slot w hs]
      rcases rule with e|⟨_,_,g⟩
      · have hwy : w ≤ y := by
          rw [e,req,mix]
          linarith only [mul_nonneg (sub_nonneg.mpr hu.le) (decline l.range.1 l.range.2)]
        refine ⟨by omega,?_,?_,?_⟩
        · intro h1 hle
          rw [mix,mul_zero,zero_add]
          exact (mul_le_mul_of_nonneg_left (u.1 (by omega)) (sub_nonneg.mpr hu.le)).trans
            (last_payment l.range.1 hwy hle e v.range.1)
        · intro h2 hle
          have d := u.2.1 (by omega) (low_state l.range.1 (hwy.trans hle))
          rw [mix,mul_zero,zero_add]
          exact (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hu.le)).trans
            (mul_le_of_le_one_left (by norm_num) (sub_le_self _ hp.le))
        · intro h3
          have d := u.2.2.1 (by omega) (by linarith only [hf])
          rw [mix,mul_zero,zero_add]
          exact (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hu.le)).trans
            (mul_le_of_le_one_left (by norm_num) (sub_le_self _ hp.le))
      · rw [zero_cost v g]
        norm_num [mix]

end
end Prophet58.Third
