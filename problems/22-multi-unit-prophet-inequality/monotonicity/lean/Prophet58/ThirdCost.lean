import Prophet58.ThirdForms
import Prophet58.Feedback

/-! Cost super-solutions for three rejections. -/

namespace Prophet58.Third
noncomputable section
open Real Set

theorem chart {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 3) :
    ∃ t ∈ Icc (0:ℝ) 1, w = 3*t^2 ∧ feedback 1 w = 2*t^3 := by
  let t := √(w/3)
  have a : 0 ≤ t := sqrt_nonneg _
  have b : t ≤ 1 := sqrt_le_one.mpr (by linarith)
  have e : w=3*t^2 := by
    unfold t
    rw [sq_sqrt (by positivity)]
    ring
  have h : takeMass 1 t = w := by norm_num [takeMass];exact e.symm
  refine ⟨t,⟨a,b⟩,e,?_⟩
  rw [← h,feedback_at 1 a]
  norm_num [passMass]

theorem U_nn {w : ℝ} (h : 0 ≤ w) : 0 ≤ U w := by unfold U; positivity
theorem V_nn {w : ℝ} (h : 0 ≤ w) : 0 ≤ V w := by unfold V; positivity

theorem U_tangent {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) :
    U w + (y-w)*U' w ≤ U y := by
  have h : 0 ≤ (y-w)^2*(81/1000+1137/10000*(y+2*w)) := by positivity
  unfold U U'
  linarith only [h]

theorem V_tangent {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) :
    V w + (y-w)*V' w ≤ V y := by
  have h : 0 ≤ (y-w)^2*(165/100000*(y^2+2*y*w+3*w^2) +
      542/100000*(y^3+2*y^2*w+3*y*w^2+4*w^3)) := by positivity
  unfold V V'
  linarith only [h]

theorem V_limit {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 2) : V y ≤ 1/5 := by
  have h := V_tangent hy (show (0:ℝ) ≤ 2 by norm_num)
  have b : 0 ≤ (2-y)*V' y := mul_nonneg (sub_nonneg.mpr hu) (by unfold V'; positivity)
  exact (le_trans (le_add_of_nonneg_right b) h).trans (by norm_num [V])

theorem first_check {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 3) :
    feedback 1 w ≤ U w + (1+feedback 1 w-w)*U' w := by
  obtain ⟨t,ht,e,f⟩ := chart hw hu
  have h := mul_nonneg (sq_nonneg t) (firstResidual_nn ht.1 ht.2)
  rw [f,e]
  unfold firstResidual G at h
  unfold U U'
  linarith only [h]

theorem second_check {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 3) :
    U (feedback 1 w) ≤ V w + (1+feedback 1 w-w)*V' w := by
  obtain ⟨t,ht,e,f⟩ := chart hw hu
  rw [f,e]
  rw [mul_comm _ (V' _)]
  exact sub_nonneg.mp (secondResidual_nn ht.1 ht.2)

theorem last_check {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 3) :
    (109/100-w)*feedback 1 w ≤ 175/1000*(1+feedback 1 w-w) := by
  obtain ⟨t,ht,e,f⟩ := chart hw hu
  rw [f,e]
  exact sub_nonneg.mp (lastResidual_nn ht.1 ht.2)

theorem decline {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 3) :
    0 ≤ 1+feedback 1 w-w := by
  obtain ⟨t,ht,e,f⟩ := chart hw hu
  rw [f,e,show 1+2*t^3-3*t^2 = (1-t)^2*(1+2*t) by ring]
  have h := ht.1
  positivity

theorem low_state {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 2) :
    feedback 1 w ≤ 109/100 := by
  obtain ⟨t,ht,e,f⟩ := chart hw (hu.trans (by norm_num))
  have h : t^2 ≤ 2/3 := by linarith only [hu,e]
  have a := pow_le_pow_left₀ (sq_nonneg t) h 3
  have b : 0 ≤ 2*t^3 := by have := ht.1; positivity
  rw [f]
  nlinarith only [b,a]

theorem comparison {p w z y : ℝ} (hp : p < 1) (e : y = req p w z)
    (F : ℝ → ℝ) (v d : ℝ) (a : v ≤ F w + (1+z-w)*d)
    (b : F w + (y-w)*d ≤ F y) :
    mix p (F w) v ≤ F y := by
  have h := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.le)
  have g := congrArg (fun x => x*d) e
  unfold req at g
  unfold mix at *
  dsimp at g
  linarith only [b,h,g]

theorem cost_bounds {b : ℕ} {cap y : ℝ} {t : Tree}
    (h : Valid 3 cap (feedback 1) b y t) :
    (b=0 → cost y t ≤ y) ∧ (b=1 → cost y t ≤ U y) ∧
    (b=2 → cost y t ≤ V y) ∧ (b=3 → cost y t ≤ 1/5) := by
  induction h with
  | full hy =>
    simp only [cost]
    exact ⟨fun _ => hy,fun _ => U_nn hy,fun _ => V_nn hy,fun _ => by norm_num⟩
  | forced => simp [cost]
  | @step b y p w s r hy hy' hp _ hu hf rule l v hl hr =>
    have h0 : 0 ≤ w := l.range.1
    have h3 : w ≤ 3 := l.range.2
    rw [cost]
    rcases rule with e|⟨_,e,g⟩
    · refine ⟨by omega,?_,?_,?_⟩
      · intro h1
        exact (mix_mono hp.le hu.le (hl.2.1 h1) (hr.1 (by omega))).trans
          (comparison hu e _ _ _ (first_check h0 h3) (U_tangent h0 hy))
      · intro h2
        exact (mix_mono hp.le hu.le (hl.2.2.1 h2) (hr.2.1 (by omega))).trans
          (comparison hu e _ _ _ (second_check h0 h3) (V_tangent h0 hy))
      · intro eq
        have u := (hr.2.2.1 (by omega)).trans (V_limit v.range.1 (by linarith only [hf]))
        exact (mix_mono hp.le hu.le (hl.2.2.2 eq) u).trans_eq (by unfold mix; ring)
    · rw [zero_cost l e,zero_cost v g]
      simp only [mix,mul_zero,add_zero]
      exact ⟨fun _ => hy,fun _ => U_nn hy,fun _ => V_nn hy,fun _ => by norm_num⟩

theorem three_cost {cap : ℝ} {t : Tree} (h : Valid 3 cap (feedback 1) 3 3 t) :
    cost 3 t ≤ 1/5 := (cost_bounds h).2.2.2 rfl

end
end Prophet58.Third
