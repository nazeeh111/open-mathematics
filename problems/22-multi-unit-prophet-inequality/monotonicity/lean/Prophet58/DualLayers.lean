import Prophet58.Pricing
import Prophet58.Dual

/-! The exact layer receiving the dual payment, prior to integration
over the reward heights of a shorter law. -/
namespace Prophet58.Dual
noncomputable section
open MeasureTheory Set

def due (m : ℕ) (q p : ℝ) :=
  Beta.slice m q 0 1 p - ((m:ℝ)+2)*p*q

theorem mixture {x a b : ℝ} (p r q : ℝ) (m : ℕ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    a*Beta.densityTerm m q p x + b*Beta.densityTerm m q r x ≤
      Beta.densityTerm m q (a*p + b*r) x := by
  unfold Beta.densityTerm
  rw [mul_left_comm a (x^m),mul_left_comm b (x^m),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx m)
  apply le_min
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)) (le_of_eq ?_)
  linear_combination q*x*hs

theorem slice_concave (m : ℕ) (q : ℝ) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (Beta.slice m q 0 1) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro p _ r _ a b ha hb hs
  have c (t : ℝ) : Continuous (Beta.densityTerm m q t) := by
    unfold Beta.densityTerm
    fun_prop
  have i (t : ℝ) := (c t).intervalIntegrable (μ := volume) 0 1
  have l : Continuous (fun x => a*Beta.densityTerm m q p x) := continuous_const.mul (c p)
  have u : Continuous (fun x => b*Beta.densityTerm m q r x) := continuous_const.mul (c r)
  have li := l.intervalIntegrable (μ := volume) 0 1
  have ui := u.intervalIntegrable (μ := volume) 0 1
  have g : (∫ x in (0:ℝ)..1, a*Beta.densityTerm m q p x+b*Beta.densityTerm m q r x)
      ≤ ∫ x in (0:ℝ)..1, Beta.densityTerm m q (a*p+b*r) x :=
    intervalIntegral.integral_mono_on zero_le_one (li.add ui) (i _)
      (fun _ hx => mixture p r q m hx.1 ha hb hs)
  rw [intervalIntegral.integral_add li ui,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at g
  simp only [smul_eq_mul,Beta.slice]
  rw [mul_left_comm a (((m:ℝ)+1)*(m+2)),mul_left_comm b (((m:ℝ)+1)*(m+2)),← mul_add]
  exact mul_le_mul_of_nonneg_left g (by positivity)

theorem one_visit (m : ℕ) (q : ℝ) (P : Label) :
    P.avg (Beta.slice m q 0 1) ≤ Beta.slice m q 0 1 P.rate :=
  (slice_concave m q).le_map_integral (Beta.continuous_slice m q 0 1).continuousOn
    isClosed_Icc (f := fun x => x) P.support (P.finite continuous_id)
    (P.finite (Beta.continuous_slice m q 0 1))

variable {t : Tree} {k m b : ℕ} {B : Functional} {q r : ℝ}

theorem visit_total (ha : Allocated m t B) (ht : Fits k b t) (q : ℝ) :
    B (Beta.slice m q 0 1) ≤ sumFee (due m q) t +
      q*(((m:ℝ)+2)*k-deficit t) := by
  induction ha generalizing k b with
  | full l =>
    cases ht
    simp [sumFee,deficit]
  | forced j P hj =>
    cases ht
    have u := Beta.slice_label m P q (le_refl 0) zero_le_one
    simp only [layer,one_pow,zero_pow (show m+1≠0 by omega),
        zero_pow (show m+2≠0 by omega),sub_zero,mul_one] at u
    simp only [sumFee,deficit,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (u.trans (min_le_right _ _)) hj).trans
      (le_of_eq ?_)
    ring
  | step P d hd hd' hs hr ihs ihr =>
    cases ht with
    | step _ _ _ sl sr =>
      have g := add_le_add (one_visit m q P)
        (mix_mono (rate_range P).1 (rate_range P).2 (ihs sl) (ihr sr))
      simp only [join,sumFee,due,deficit,Nat.cast_succ,mix] at g ⊢
      linarith only [g]

theorem due_lower (h : Allocated m t B) (ht : Fits (k+1) (m+2) t)
    (hp : Pooled k m r B) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ((m:ℝ)+2)*r*Beta.capped q (k+m+2) (k+1) +
      q*(deficit t - ((m:ℝ)+2)*(k+1:ℝ)) ≤ sumFee (due m q) t := by
  have h₁ : (∫ p in (0:ℝ)..1, Beta.dens k (m+1) p * Beta.slice m q 0 1 p) =
      ((m:ℝ)+1)*((m:ℝ)+2)*Beta.splitIntegral k m q := by
    unfold Beta.splitIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [Beta.dens,Beta.slice,Beta.densityTerm]
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  have e := visit_total h ht q
  rw [hp _ (Beta.continuous_slice _ _ _ _),aggregate,h₁,Nat.cast_succ] at e
  rw [Beta.split_benchmark k m hq hu]
  linarith only [e]

end
end Prophet58.Dual
