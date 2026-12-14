import Prophet58.Feedback

/-!
For exactly two rejections one cubic suffices. There are no
support-cutoff or pricing estimates in this bound.
-/

namespace Prophet58.Second
noncomputable section

theorem quadratic (w : ℝ) : feedback 0 w = w^2/4 := by
  norm_num [feedback,passMass]
  ring

theorem cubic_bound {p w y : ℝ} (hp : p ≤ 1) (hw : 0 ≤ w) (hy : y ≤ 1)
    (e : y = req p w (feedback 0 w)) :
    w ≤ 1 ∧ mix p (w^3/7) (feedback 0 w) ≤ y^3/7 := by
  rw [quadratic,req,mix] at e
  have shift : y - w = (1-p)*(1-w/2)^2 := by rw [e]; ring
  have hw' : w ≤ y := sub_nonneg.mp (by rw [shift]; exact mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _))
  have u := hw'.trans hy
  refine ⟨u,?_⟩
  have a := mul_nonneg (sq_nonneg (y-w)) (show 0 ≤ y+2*w by linarith only [hw,hw'])
  have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg w))
    (mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 5-3*w by linarith only [u]))
  have c := congrArg (fun t => w^2*t) shift
  dsimp at c
  rw [mix,quadratic]
  linarith only [a,b,c]

theorem cost_bound {b : ℕ} {cap y : ℝ} {t : Tree}
    (h : Valid 2 cap (feedback 0) b y t) :
    (b = 0 → cost y t ≤ y) ∧
    (b = 1 → y ≤ 1 → cost y t ≤ y^3/7) ∧
    (b = 2 → cost y t ≤ 1/7) := by
  induction h with
  | full hy =>
    simp only [cost]
    exact ⟨fun _ => hy,fun _ _ => by positivity,fun _ => by norm_num⟩
  | forced => simp [cost]
  | @step b y p w s r hy hy' hp _ hu hf rule l v hl hr =>
    rw [cost]
    refine ⟨by omega,?_,?_⟩
    · intro h1 hle
      have he : b = 0 := by omega
      rcases rule with e | ⟨_,e,g⟩
      · obtain ⟨hw,hw'⟩ := cubic_bound hu.le l.range.1 hle e
        exact (mix_mono hp.le hu.le (hl.2.1 h1 hw) (hr.1 he)).trans hw'
      · rw [zero_cost l e,zero_cost v g]
        simp only [mix,mul_zero,add_zero]
        positivity
    · intro h2
      have hu' : feedback 0 w ≤ 1 := by linarith only [hf]
      have e : cost (feedback 0 w) r ≤ 1/7 := by
        apply (hr.2.1 (by omega) hu').trans
        exact div_le_div_of_nonneg_right (pow_le_one₀ v.range.1 hu') (by norm_num)
      exact (mix_mono hp.le hu.le (hl.2.2 h2) e).trans_eq (by unfold mix; ring)

theorem two_cost {cap : ℝ} {t : Tree}
    (h : Valid 2 cap (feedback 0) 2 2 t) : cost 2 t ≤ 1/7 :=
  (cost_bound h).2.2 rfl

end
end Prophet58.Second
