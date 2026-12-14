import Prophet58.PairHinge
import Prophet58.PairCost
import Prophet58.PairMoment

/-! The squared hinge prices the interior moves. A separate hinge
converts the forced deficit to a bound on the forced length. -/
namespace Prophet58.Pair
noncomputable section
open MeasureTheory Set Real

theorem rate_bound (m : ℕ) (hm : 252 ≤ m) :
    0 ≤ val (1+1) (1+m+3) ∧ val (1+1) (1+m+3) ≤ 841/1000 := by
  refine ⟨val_lower (fun L => div_nonneg (online_nonnegative _ _ _) ?_),?_⟩
  · exact L.positive.le.trans (prophet_min L _ _)
  · linarith only [loss m hm]

theorem linear_rebate {m : ℕ} {A : Functional} {t : Tree} (h : Allocated m t A)
    (p : ℝ) : (1-p)*forced t ≤ deficit t + A (hinge p) := by
  induction h with
  | full => simp [forced,deficit]
  | forced j P hj =>
    have e : P.avg (fun x => x-p) ≤ P.avg (hinge p) :=
      integral_mono (P.finite (continuous_id.sub continuous_const))
        (P.finite (hinge_cont p)) (fun x => le_max_right _ _)
    have a : P.avg (fun x => x-p) = P.rate-p := by
      rw [Label.avg,integral_sub (P.finite (g := fun x => x) continuous_id) (integrable_const p),
        integral_const,measureReal_univ_eq_one,one_smul]
      rfl
    rw [a] at e
    simp only [forced,deficit]
    linarith only [mul_le_mul_of_nonneg_left e hj]
  | step P d hd hd' s r l u =>
    have a : 0 ≤ P.avg (hinge p) := integral_nonneg (fun _ => le_max_left _ _)
    have b := mix_mono (rate_range P).1 (rate_range P).2 l u
    rw [forced,deficit,join]
    unfold mix at *
    linarith only [a,b]

theorem fixed_rebate {m : ℕ} (hm : 252 ≤ m) :
    (1-7/200:ℝ)^(m+3)*(2+(m+2:ℝ)*(7/200)) ≤ 13/10000 := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ,pow_succ _ (m+3)]
    have a : (0:ℝ) ≤ (1-7/200)^(m+3) := by positivity
    have u := mul_nonneg a (Nat.cast_nonneg (α := ℝ) m)
    linarith only [a,u]

theorem forced_bound {m : ℕ} (hm : 252 ≤ m) (C : Calibration 1 m) :
    193/200*forced C.t ≤ deficit C.t + 11/10000 := by
  have v := linear_rebate C.allocated (7/200)
  rw [C.pool _ (hinge_cont _),← Threshold.supplied,
    first_hinge _ (by norm_num) (by norm_num),Nat.cast_succ] at v
  have u := rate_bound m hm
  have a := mul_le_mul u.2 (fixed_rebate hm) (by positivity) (by norm_num)
  rw [show (m:ℝ)+1+1=m+2 by ring] at v
  linarith only [v,a]

theorem major {N p : ℝ} (hn : 0 < N) : ConvexOn ℝ (Icc (0:ℝ) p) (fee N) := by
  rw [fee_eq hn]
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul,squared]
  let c := 23/10/N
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
  have e := mul_le_mul_of_nonneg_left (h2.trans h3) (show 0 ≤ N/10 by positivity)
  unfold c at e
  linarith only [e]

theorem fee_rule {N : ℝ} (hn : 0 < N) (p : ℝ) :
    Tariff p (fee N) (fee N) 0 0 where
  allowance := le_rfl
  continuous := fee_cont hn
  convex := major hn
  interior := fun _ _ _ => by simp
  forced := fun x _ _ => by rw [zero_mul];exact fee_nn hn x

end
end Prophet58.Pair
