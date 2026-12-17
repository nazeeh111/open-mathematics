import Prophet58.RebateDual
import Prophet58.PairHinge
import Prophet58.Calibrated

/-! Jensen's inequality at each visit, including the pooled forced
suffix. A fixed fraction of the exact deficit pays the terminal offset. -/
namespace Prophet58.Rebate
noncomputable section
open MeasureTheory Set
open Pair (hinge squared squared_cont)

theorem payment_eq {N : ℝ} (hn : 0 < N) :
    payment N = fun x => 1/32*N * squared (17/4/N) x := by
  funext x
  have h : max 0 (N*x-17/4) = N*max 0 (x-17/4/N) := by
    rw [mul_max_of_nonneg _ _ hn.le,mul_zero,mul_sub,mul_div_cancel₀ _ hn.ne']
  unfold payment premium squared hinge
  rw [h]
  field_simp
  ring

theorem payment_cont (N : ℝ) : Continuous (payment N) := by
  unfold payment premium
  fun_prop

theorem major {N p : ℝ} (hn : 0 < N) : ConvexOn ℝ (Icc (0:ℝ) p) (payment N) := by
  rw [payment_eq hn]
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul,squared]
  let c := 17/4/N
  have h1 : hinge c (a*x+b*y) ≤ a*hinge c x + b*hinge c y := by
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · have hx : x-c ≤ hinge c x := le_max_right _ _
      have hy : y-c ≤ hinge c y := le_max_right _ _
      linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
        congrArg (fun t => t*c) e]
  have h2 := pow_le_pow_left₀ (show 0 ≤ hinge c (a*x+b*y) from le_max_left _ _) h1 2
  have h3 : (a*hinge c x + b*hinge c y)^2 ≤ a*hinge c x^2+b*hinge c y^2 := by
    have t := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (hinge c x-hinge c y))
    linarith only [t,congrArg (fun z => z*(a*hinge c x^2+b*hinge c y^2)) e]
  have e := mul_le_mul_of_nonneg_left (h2.trans h3) (show 0 ≤ 1/32*N by positivity)
  unfold c at e
  linarith only [e]


theorem average {N : ℝ} (hn : 0 < N) (P : Label) :
    payment N P.rate ≤ P.avg (payment N) :=
  (major (p := 1) hn).map_integral_le (payment_cont N).continuousOn
    isClosed_Icc (f := fun x => x) P.support (P.finite continuous_id)
      (P.finite (payment_cont N))

theorem allocation {m : ℕ} {N : ℝ} {A : Functional} {t : Tree}
    (hn : 120 ≤ N) (h : Allocated m t A) :
    sumFee (payment N) t + 5*forced t / 16 ≤ A (payment N) + 1/3*deficit t := by
  have n : 0 < N := by linarith only [hn]
  induction h with
  | full => simp [forced,deficit,sumFee]
  | forced j P hj =>
    have y := (terminal hn P.rate).trans (add_le_add (average n P) le_rfl)
    simp only [forced,deficit,sumFee]
    linarith only [mul_le_mul_of_nonneg_left y hj]
  | step P d hd hd' s r l u =>
    have b := mix_mono (rate_range P).1 (rate_range P).2 l u
    rw [forced,deficit,sumFee,Prophet58.join]
    unfold mix at *
    linarith only [average n P,b]

end
end Prophet58.Rebate
