import Prophet58.Labels
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
Entropy for allocated trees. The only global input for the label calculation
is equality of the pooled integrals for continuous test functions. The bound
includes both stopped suffixes, including a heterogeneous forced suffix.
-/

namespace Prophet58
noncomputable section
open MeasureTheory Real

theorem phi_continuous (a : ℝ) : Continuous (phi a) := by
  unfold phi
  simp only [mul_sub]
  exact (continuous_mul_log.sub (continuous_id'.mul continuous_const)).add
    ((continuous_mul_log.comp (continuous_const.sub continuous_id')).sub
      ((continuous_const.sub continuous_id').mul continuous_const))

theorem phi_nonnegative {a p : ℝ} (ha : 0 < a) (hb : a < 1)
    (hp : 0 ≤ p) (hq : p ≤ 1) : 0 ≤ phi a p := by
  have h := log_sum hp hq ha hb zero_lt_one zero_lt_one
  simpa [mix] using h

theorem phi_affine {p x : ℝ} (a : ℝ) (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hy : x ≤ 1) :
    mix x (log p-log a) (log (1-p)-log (1-a)) ≤ phi a x := by
  have h := phi_nonnegative hp hq hx hy
  unfold phi mix at *
  linarith only [h]

theorem avg_mix (P : Label) (s r : ℝ) :
    P.avg (fun x => mix x s r) = mix P.rate s r := by
  have h := P.finite (g := fun x => x) continuous_id
  have h1 := integrable_const (μ := P.μ) (1:ℝ)
  have h2 : Integrable (fun x => (1-x)*r) P.μ := (h1.sub h).mul_const r
  unfold Label.rate Label.avg mix
  rw [integral_add (h.mul_const s) h2,integral_mul_const,integral_mul_const,
    integral_sub h1 h,integral_const,measureReal_univ_eq_one,one_smul]

theorem avg_minorant (P : Label) (a s r : ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ 1 → mix x s r ≤ phi a x) :
    mix P.rate s r ≤ P.avg (phi a) := by
  rw [← avg_mix]
  have h1 : Continuous (fun x => mix x s r) := by unfold mix; fun_prop
  exact integral_mono_ae (P.finite h1) (P.finite (phi_continuous a))
    (P.support.mono fun x hx => h x hx.1 hx.2)

theorem phi_avg (P : Label) (a : ℝ) (hp : 0 < P.rate) (hq : P.rate < 1) :
    phi a P.rate ≤ P.avg (phi a) :=
  avg_minorant P a _ _ (fun _ hx hy => phi_affine a hp hq hx hy)

def forcePrice (a u : ℝ) := -log (a+(1-a)*exp (-u))

theorem forced_price (P : Label) {a : ℝ} (ha : 0 < a) (hb : a < 1) (u : ℝ) :
    forcePrice a u - u*(1-P.rate) ≤ P.avg (phi a) := by
  have h : ∀ x, 0 ≤ x → x ≤ 1 →
      mix x (forcePrice a u) (forcePrice a u-u) ≤ phi a x := by
    intro x hx hy
    exact le_trans (le_of_eq (by unfold mix forcePrice; ring))
      (Prophet58.support hx hy ha hb u)
  apply le_trans _ (avg_minorant P a _ _ h)
  exact le_of_eq (by unfold mix; ring)

variable {m k b : ℕ} {t : Tree} {A : Functional} {r M cap y a : ℝ} {f : ℝ → ℝ}

theorem alloc_information
    (h : Allocated m t A) (v : Valid M cap f b y t)
    (ha : 0 < a) (hb : a < 1) (u : ℝ) :
    sumFee (phi a) t + forcePrice a u * forced t - u * deficit t ≤ A (phi a) := by
  induction h generalizing b y with
  | full => simp only [sumFee,forced,deficit,mul_zero,add_zero,sub_zero,le_refl]
  | forced j P hj =>
    have h := mul_le_mul_of_nonneg_left (forced_price P ha hb u) hj
    simp only [sumFee,forced,deficit]
    linarith only [h]
  | step P d hd hd' hs hr ihl ihr =>
    generalize hz : ((m:ℝ)+1)*d^(m+2) = z at v
    cases v with
    | step _ _ hp _ hp1 _ _ vl vr =>
      have z := add_le_add (phi_avg P a hp hp1)
        (mix_mono hp.le hp1.le (ihl vl) (ihr vr))
      simp only [join,sumFee,forced,deficit]
      unfold mix at z ⊢
      linarith only [z]

def rate (k m : ℕ) : ℝ := ((k:ℝ)+1)/(k+m+3:ℝ)

theorem rate_bounds (k m : ℕ) : 0 < rate k m ∧ rate k m < 1 := by
  unfold rate
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith [show 0 ≤ (m:ℝ) by positivity]

def info (k m : ℕ) : ℝ := aggregate k m (phi (rate k m))

/-- The sequence of conditional probabilities can depend on the whole past.
The reference moment uses the constant probability (k+1)/(k+m+3). -/
theorem stopped_bound
    (h : Allocated m t A) (v : Valid M cap f b y t)
    (ht : Fits (k+1) (m+2) t) (hp : Pooled k m r A) (s u : ℝ) :
    -log (reference (rate k m) s (forcePrice (rate k m) u) t) - info k m ≤
      (s+u-info k m/(k+1:ℝ))*deficit t := by
  obtain ⟨ha,hb⟩ := rate_bounds k m
  have hv := alloc_information h v ha hb u
  obtain ⟨hc,hl⟩ := exact_masses h ht hp
  rw [hp _ (phi_continuous _)] at hv
  refine boundary_elimination v ha hb ?_ ?_
  · rw [hl,hc,rate,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  · rw [hc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [hc] at hv
    unfold info
    linarith only [hv]

theorem moment_test {s u H z K H₀ R C : ℝ}
    (hr : 0 < R) (hH : H ≤ H₀) (hz : z/K ≤ 1)
    (hs : 0 < s+u-H/K)
    (upper : R < exp (-H₀-(s+u-H₀/K)*z))
    (entropy : -log R - H ≤ (s+u-H/K)*C) :
    z < C := by
  have hr' := log_lt_log hr upper
  rw [log_exp] at hr'
  have m := mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hz)
  rw [div_eq_mul_inv] at m
  simp only [div_eq_mul_inv] at hr' entropy hs
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [hr',m,entropy]

end
end Prophet58
