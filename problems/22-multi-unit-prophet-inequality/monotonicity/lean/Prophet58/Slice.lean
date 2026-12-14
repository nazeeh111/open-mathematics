import Prophet58.Beta
import Prophet58.Tree

/-!
The integrated label contribution at a visit. Conditioning on the beta
multiplier lying in an arbitrary interval [a,b] gives bounds by two
affine functions of the original label. Taking the smaller of the two
expectations works without any nonatomicity assumption on a visit.
-/

namespace Prophet58
noncomputable section
open MeasureTheory Set

structure Label where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1

instance labelProbability (P : Label) : IsProbabilityMeasure P.μ := P.prob

def Label.avg (P : Label) (f : ℝ → ℝ) := ∫ x, f x ∂P.μ
def Label.rate (P : Label) := P.avg (fun x => x)

theorem Label.finite (P : Label) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g P.μ := by
  have h : IntegrableOn g (Icc 0 1) P.μ := hg.integrableOn_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem P.support] at h

theorem avg_layer (P : Label) {f : ℝ → ℝ} (hf : Continuous f) (w z q : ℝ)
    (h : ∀ x, f x ≤ layer q (x*w) ((1-x)*z)) :
    P.avg f ≤ layer q (P.rate*w) ((1-P.rate)*z) := by
  have g := P.finite (g := fun x => x) continuous_id
  have one := integrable_const (μ := P.μ) (1:ℝ)
  have a := g.mul_const w
  have b : Integrable (fun x => (1-x)*z) P.μ := (one.sub g).mul_const z
  have left := integral_mono (P.finite hf) a
    (show ∀ x, f x ≤ x*w from fun x => (h x).trans (min_le_left _ _))
  have right := integral_mono (P.finite hf) ((a.add b).const_mul q)
    (show ∀ x, f x ≤ q*(x*w+(1-x)*z) from fun x => (h x).trans (min_le_right _ _))
  rw [integral_mul_const] at left
  simp only [Pi.add_apply] at right
  rw [integral_const_mul,integral_add a b,integral_mul_const,integral_mul_const,
      integral_sub one g,integral_const,measureReal_univ_eq_one,one_smul] at right
  exact le_min left right

namespace Beta

def densityTerm (m : ℕ) (q p x : ℝ) := x^m*min p (q*(p+(1-p)*x))

def slice (m : ℕ) (q a b p : ℝ) :=
  ((m:ℝ)+1)*((m:ℝ)+2)*(∫ x in a..b, densityTerm m q p x)

theorem continuous_slice (m : ℕ) (q a b : ℝ) : Continuous (slice m q a b) := by
  have h : Continuous (Function.uncurry (densityTerm m q)) := by
    unfold Function.uncurry densityTerm
    fun_prop
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h a b)

theorem power_segment (m : ℕ) (a b : ℝ) :
    ((m:ℝ)+1)*(∫ x in a..b, x^m) = b^(m+1)-a^(m+1) := by
  have c : Continuous (fun x : ℝ => x^m) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) 0 a) (c.intervalIntegrable (μ := volume) a b)
  rw [power_scale m a,power_scale m b] at h
  have h₁ := congrArg (fun x => ((m:ℝ)+1)*x) h
  have h₂ := congrArg (fun x => (b^(m+1)-a^(m+1))*x) (unit_power m)
  dsimp only at h₁ h₂
  linarith only [h₁,h₂]

theorem slice_bound (m : ℕ) (q p : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    slice m q a b p ≤ layer q (p*(((m:ℝ)+2)*(b^(m+1)-a^(m+1))))
      ((1-p)*(((m:ℝ)+1)*(b^(m+2)-a^(m+2)))) := by
  let f := fun x : ℝ => x^m*p
  let g := fun x : ℝ => x^(m+1)*(1-p)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Continuous (densityTerm m q p) := by unfold densityTerm; fun_prop
  have i := hf.intervalIntegrable (μ := volume) a b
  have j := hg.intervalIntegrable (μ := volume) a b
  have k := ht.intervalIntegrable (μ := volume) a b
  have h₁ : (∫ x in a..b, densityTerm m q p x) ≤ ∫ x in a..b, f x := by
    apply intervalIntegral.integral_mono_on hb k i
    intro x hx
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg (ha.trans hx.1) _)
  have h₂ : (∫ x in a..b, densityTerm m q p x) ≤ ∫ x in a..b, q*(f x+g x) := by
    apply intervalIntegral.integral_mono_on hb k ((i.add j).const_mul q)
    intro x hx
    refine (mul_le_mul_of_nonneg_left (min_le_right p (q*(p+(1-p)*x)))
       (pow_nonneg (ha.trans hx.1) m)).trans (le_of_eq ?_)
    unfold f g
    rw [pow_succ]
    ring
  have sf : (∫ x in a..b, f x) = (∫ x in a..b,x^m)*p :=
    intervalIntegral.integral_mul_const _ _
  have sg : (∫ x in a..b, g x) = (∫ x in a..b,x^(m+1))*(1-p) :=
    intervalIntegral.integral_mul_const _ _
  rw [sf] at h₁
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add i j,sf,sg] at h₂
  have z := power_segment (m+1) a b
  rw [Nat.cast_succ,show (m:ℝ)+1+1=m+2 by ring] at z
  have h0 : 0 ≤ ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
  unfold layer slice
  rw [← power_segment m a b,← z]
  exact le_min ((mul_le_mul_of_nonneg_left h₁ h0).trans (le_of_eq (by ring)))
    ((mul_le_mul_of_nonneg_left h₂ h0).trans (le_of_eq (by ring)))

theorem slice_label (m : ℕ) (P : Label) (q : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    P.avg (slice m q a b) ≤ layer q (P.rate*(((m:ℝ)+2)*(b^(m+1)-a^(m+1))))
      ((1-P.rate)*(((m:ℝ)+1)*(b^(m+2)-a^(m+2)))) :=
  avg_layer P (continuous_slice _ _ _ _) _ _ _ (fun x => slice_bound m q x ha hb)

theorem slice_split (m : ℕ) (P : Label) (q d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    P.avg (slice m q 0 1) ≤ split ((m:ℝ)+2) q P.rate
        (((m:ℝ)+2)*d^(m+1)) (((m:ℝ)+1)*d^(m+2)) := by
  have a := slice_label m P q (le_refl 0) hd
  have b := slice_label m P q hd hd'
  have cut : ∀ x, slice m q 0 1 x = slice m q 0 d x + slice m q d 1 x := by
    intro x
    have h : Continuous (densityTerm m q x) := by unfold densityTerm; fun_prop
    unfold slice
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  have cut' : P.avg (slice m q 0 1) = P.avg (slice m q 0 d) + P.avg (slice m q d 1) := by
    unfold Label.avg
    rw [funext cut,integral_add (P.finite (continuous_slice _ _ _ _))
      (P.finite (continuous_slice _ _ _ _))]
  simp only [zero_pow (show m+1≠0 by omega),zero_pow (show m+2≠0 by omega),
    sub_zero] at a
  rw [one_pow,one_pow,
    show ((m:ℝ)+2)*(1-d^(m+1)) = m+2 - (m+2:ℝ)*d^(m+1) by ring,
    show ((m:ℝ)+1)*(1-d^(m+2)) = m+2-1 - (m+1:ℝ)*d^(m+2) by ring] at b
  rw [cut']
  exact add_le_add a b

end Beta
end
end Prophet58
