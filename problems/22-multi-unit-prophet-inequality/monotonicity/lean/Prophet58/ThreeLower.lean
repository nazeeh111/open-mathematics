import Prophet58.Single

/-!
A direct lower certificate on every eligible distribution for two
choices and three observations. It uses two rational cutoffs, independent
of the algebraic formula for the exact value.
-/

namespace Prophet58.Three
noncomputable section
open MeasureTheory

def z : ℝ := 47414221103522196481551643 / 10^26
def p : ℝ := 76277870247393400022101855 / 10^26
def a : ℝ := 3*z^2/(1+2*z^3/3)
def c : ℝ := 2*z/3
def lower : ℝ := 933653169806768366270636221 / 10^27

theorem tangent {s r x q : ℝ} (hx : 0 ≤ x)
    (h₀ : lower*(2*x^3) ≤ r)
    (h₁ : lower*(2*x^3+(3-3*x^2)) ≤ r+s)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    lower*(3*q-q^3) ≤ r+s*q := by
  have hr : 0 ≤ lower := by norm_num [lower]
  have h := mul_nonneg (mul_nonneg hr (sq_nonneg (q-x)))
    (show 0 ≤ q+2*x by linarith only [hq,hx])
  linarith only [h,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left h₁ hq]

theorem cuts : 0 < c ∧ c < a ∧ a < 1 := by norm_num [c,a,z]

theorem certificate {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    lower*Beta.capped q 3 2 ≤ min a q + a*min c q + (2-a-a*c)*q := by
  have cap : Beta.capped q 3 2 = 3*q-q^3 := by
    rw [nearly_full]
    norm_num
  rw [cap]
  rcases le_total q c with h | h
  · rw [min_eq_right h,min_eq_right (h.trans cuts.2.1.le)]
    have u := tangent (s := 3-a*c) (r := 0) (x := 0) le_rfl
      (by norm_num) (by norm_num [lower,a,c,z]) hq hq'
    linarith only [u]
  rw [min_eq_left h]
  rcases le_total q a with h | h
  · rw [min_eq_right h]
    have u := tangent (s := 3-a-a*c) (r := a*c) (x := z) (by norm_num [z])
      (by norm_num [lower,a,c,z]) (by norm_num [lower,a,c,z]) hq hq'
    linarith only [u]
  · rw [min_eq_left h]
    have u := tangent (s := 2-a-a*c) (r := a*(1+c)) (x := p) (by norm_num [p])
      (by norm_num [lower,a,c,z,p]) (by norm_num [lower,a,c,z,p]) hq hq'
    linarith only [u]

def take (L : Law) (q : ℝ) := ∫ t, min q (freq L t) ∂heights

theorem take_int (L : Law) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Integrable (fun t => min q (freq L t)) heights := by
  simpa [layer] using int_layer L hq (sub_nonneg.mpr hq')

theorem cut_step (L : Law) (n k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    take L q + q*online L n k + (1-q)*online L n (k+1) ≤ online L (n+1) (k+1) := by
  simpa [layer,take] using row_value L n k hq (sub_nonneg.mpr hq')

theorem all_laws (L : Law) :
    lower * prophet L 3 2 ≤ online L 3 2 := by
  obtain ⟨hc,hca,ha⟩ := cuts
  have ht := hc.trans hca
  have hs := hca.trans ha
  have i := take_int L ht.le ha.le
  have j := (take_int L hc.le hs.le).const_mul a
  have k := (freq_int L).const_mul (2-a-a*c)
  have ij : Integrable (fun t => min a (freq L t)+a*min c (freq L t)) heights := i.add j
  have u := integral_mono ((prophet_integrable L 3 2).const_mul lower)
    ((i.add j).add k) (fun t => certificate (freq_range L t).1 (freq_range L t).2)
  simp only [Pi.add_apply] at u
  rw [integral_const_mul,integral_add ij k,integral_add i j,integral_const_mul,
      integral_const_mul,freq_mean] at u
  have v := cut_step L 2 1 ht.le ha.le
  have w := cut_step L 1 0 hc.le hs.le
  rw [online_full L 2 2 le_rfl] at v
  rw [show online L 1 0 = 0 from rfl,online_full L 1 1 le_rfl] at w
  push_cast at v w
  unfold prophet; unfold take at v w
  linarith only [u,v,mul_le_mul_of_nonneg_left w ht.le]

theorem universal_lower : 93365316980676836627063622 / 10^26 < val 2 3 := by
  have e : lower ≤ val 2 3 := by
    apply val_lower
    intro L
    have h : 0 < prophet L 3 2 := L.positive.trans_le (prophet_min L 2 1)
    exact (le_div_iff₀ h).mpr (all_laws L)
  exact lt_of_lt_of_le (by norm_num [lower]) e

end
end Prophet58.Three
