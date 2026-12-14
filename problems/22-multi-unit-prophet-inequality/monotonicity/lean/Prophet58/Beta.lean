import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The beta identity as a Lebesgue integral. The exponents k,m here
represent k+1 selection slots and m+2 rejections in the longer game. -/

namespace Prophet58.Beta
noncomputable section
open MeasureTheory Set
open scoped Interval

theorem triangle_swap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ p in (0:ℝ)..1, ∫ w in p..1, f p w) =
      ∫ w in (0:ℝ)..1, ∫ p in (0:ℝ)..w, f p w := by
  let s := Ioc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict s
  let g := fun p w : ℝ => if p < w then f p w else 0
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    have h : IntegrableOn (Function.uncurry f)
        (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    have E : Function.uncurry g =
        {z : ℝ × ℝ | z.1 < z.2}.indicator (Function.uncurry f) := by
      funext z
      simp [Function.uncurry,g,Set.indicator]
    rw [E]
    exact hi.indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ p, ∫ w, g p w ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro p hp
      have e : g p = (Ioi p).indicator (f p) := by
        funext w
        simp [g,Set.indicator]
      dsimp only
      rw [intervalIntegral.integral_of_le hp.2,e,integral_indicator measurableSet_Ioi]
      unfold μ s
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm,
          Ioc_inter_Ioi, sup_eq_right.mpr hp.1.le]
    _ = ∫ w, ∫ p, g p w ∂μ ∂μ := integral_integral_swap hg
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro w hw
      have e : (fun p => g p w) = (Iio w).indicator (fun p => f p w) := by
        funext p
        simp [g,Set.indicator]
      have he : Iio w ∩ s = Ioo 0 w := by
        ext x
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hw.2⟩⟩
      dsimp only
      rw [intervalIntegral.integral_of_le hw.1.le,e,
          integral_indicator measurableSet_Iio]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Iio, he, integral_Ioc_eq_integral_Ioo]


/-- All the moments of the uniform measure, by integration over a triangle. -/
theorem power_scale (n : ℕ) (w : ℝ) :
    (∫ p in (0:ℝ)..w, p^n) =
      w^(n+1) * (∫ p in (0:ℝ)..1, p^n) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun x : ℝ => x^n) w
  simp only [smul_eq_mul, mul_zero, mul_one, mul_pow,
    intervalIntegral.integral_const_mul] at h
  rw [← h,pow_succ]
  ring

theorem unit_power (n : ℕ) :
    ((n:ℝ)+1) * (∫ p in (0:ℝ)..1, p^n) = 1 := by
  induction n with
  | zero => simp [intervalIntegral.integral_const]
  | succ n ih =>
    have e := triangle_swap (fun p _ => p^n) (by unfold Function.uncurry; fun_prop)
    have hc : Continuous (fun x : ℝ => x^n) := by fun_prop
    have hc' : Continuous (fun x : ℝ => x^(n+1)) := by fun_prop
    have cl : ∀ p : ℝ, (∫ _ in p..1, p^n) = p^n-p^(n+1) := by
      intro p
      rw [intervalIntegral.integral_const,smul_eq_mul,pow_succ]
      ring
    have hfun : (fun w : ℝ => ∫ x in (0:ℝ)..w, x^n) =
        (fun w : ℝ => w^(n+1) * (∫ x in (0:ℝ)..1, x^n)) := funext (power_scale n)
    simp_rw [cl] at e
    rw [hfun] at e
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const] at e
    have m := congrArg (fun x => ((n:ℝ)+1)*x) e
    have l := congrArg (fun x => x * (∫ p in (0:ℝ)..1, p^(n+1))) ih
    dsimp at m l
    rw [Nat.cast_succ]
    linarith only [ih,m,l]


def kernel (k m : ℕ) (q p w : ℝ) := p^k * (w-p)^m * min p (q*w)

theorem first_change (k m : ℕ) (q p : ℝ) :
    (∫ b in (0:ℝ)..1, p^k * (1-p)^(m+1) * b^m * min p (q*(p+(1-p)*b))) =
      ∫ w in p..1, kernel k m q p w := by
  have e := intervalIntegral.smul_integral_comp_add_mul
    (a := 0) (b := 1) (kernel k m q p) (1-p) p
  rw [smul_eq_mul,show p+(1-p)*0=p by ring,show p+(1-p)*1=1 by ring] at e
  rw [← e, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b _
  dsimp only [kernel]
  rw [show p+(1-p)*b-p = (1-p)*b by ring,mul_pow,pow_succ]
  ring

def raw (k m : ℕ) (q : ℝ) :=
  ∫ x in (0:ℝ)..1, x^k * (1-x)^m * min x q

theorem second_change (k m : ℕ) (q w : ℝ) (hw : 0 ≤ w) :
    (∫ p in (0:ℝ)..w, kernel k m q p w) = w^(k+m+2) * raw k m q := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun p => kernel k m q p w) w
  rw [smul_eq_mul,mul_zero,mul_one] at e
  unfold raw
  rw [← e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [kernel]
  rw [show w-w*x=w*(1-x) by ring, mul_pow,mul_pow, mul_comm q w,
      ← mul_min_of_nonneg _ _ hw,pow_add,pow_add]
  ring

def splitIntegral (k m : ℕ) (q : ℝ) :=
  ∫ p in (0:ℝ)..1,
    ∫ b in (0:ℝ)..1, p^k * (1-p)^(m+1) * b^m * min p (q*(p+(1-p)*b))

theorem split_integral (k m : ℕ) (q : ℝ) :
    ((k:ℝ)+m+3)*splitIntegral k m q = raw k m q := by
  have hc : Continuous (Function.uncurry (kernel k m q)) := by
    unfold Function.uncurry kernel
    fun_prop
  have e : splitIntegral k m q = ∫ w in (0:ℝ)..1, w^(k+m+2)*raw k m q := by
    unfold splitIntegral
    simp_rw [first_change k m q]
    rw [triangle_swap _ hc]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [Set.uIcc_of_le zero_le_one] at hw
    exact second_change k m q w hw.1
  have he : ((k:ℝ)+m+3) = (((k+m+2 : ℕ):ℝ)+1) := by push_cast; ring
  rw [e,intervalIntegral.integral_mul_const,← mul_assoc,he,unit_power,one_mul]

def norm (k m : ℕ) : ℝ :=
  ((k+m+1).factorial : ℝ) / ((k.factorial:ℝ) * m.factorial)

theorem coefficient (k m : ℕ) :
    norm k (m+1) * (m+1:ℝ) = ((k:ℝ)+m+2) * norm k m := by
  unfold norm
  rw [show k+(m+1)+1 = k+m+1+1 by omega, Nat.factorial_succ (k+m+1),
      Nat.factorial_succ m]
  push_cast
  have f1 : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have f2 : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  field_simp
  ring

/-- Exact pushforward for every quantile, with both beta normalisations. -/
theorem beta_layer (k m : ℕ) (q : ℝ) :
    ((k:ℝ)+m+3) * (norm k (m+1) * (m+1:ℝ)) * splitIntegral k m q =
      ((k:ℝ)+m+2) * norm k m * raw k m q := by
  rw [coefficient, mul_comm ((k:ℝ)+m+3),mul_assoc,split_integral]

end
end Prophet58.Beta
