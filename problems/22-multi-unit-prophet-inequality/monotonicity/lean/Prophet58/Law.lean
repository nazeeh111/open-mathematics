import Prophet58.Tree
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FunProp

/-! One actual distribution throughout the online recurrence. For each fixed
law the use of identical independent draws is expressed by taking the same
expectation in every Bellman step. -/

namespace Prophet58
noncomputable section
open MeasureTheory Set Filter

structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  nn : (0 : ℝ → ℝ) ≤ᵐ[μ] (fun x => x)
  finite : Integrable (fun x => x) μ
  positive : 0 < ∫ x, x ∂μ

instance (L : Law) : IsProbabilityMeasure L.μ := L.prob

abbrev heights := (volume : Measure ℝ).restrict (Ioi 0)

def tail (L : Law) (g : ℝ → ℝ) (t : ℝ) : ℝ := L.μ.real {x | t < g x}
def freq (L : Law) := tail L (fun x => x)
def mean (L : Law) : ℝ := ∫ x, x ∂L.μ

theorem tail_integrable {L : Law} {g : ℝ → ℝ}
    (hf : Integrable g L.μ) (hg : 0 ≤ᵐ[L.μ] g) :
    Integrable (tail L g) heights := by
  have m : Antitone (fun t => L.μ {x | t < g x}) :=
    fun _ _ h => measure_mono (fun _ e => lt_of_le_of_lt h e)
  apply integrable_toReal_of_lintegral_ne_top m.measurable.aemeasurable
  unfold heights
  rw [← lintegral_eq_lintegral_meas_lt L.μ hg hf.aemeasurable]
  exact hf.lintegral_lt_top.ne

theorem tail_integral {L : Law} {g : ℝ → ℝ}
    (hf : Integrable g L.μ) (hg : 0 ≤ᵐ[L.μ] g) :
    (∫ t, tail L g t ∂heights) = ∫ x, g x ∂L.μ :=
  (hf.integral_eq_integral_meas_lt hg).symm

theorem freq_range (L : Law) (t : ℝ) : 0 ≤ freq L t ∧ freq L t ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  unfold freq tail
  exact (measureReal_mono (μ := L.μ) (subset_univ _)).trans
    (le_of_eq measureReal_univ_eq_one)

theorem freq_int (L : Law) : Integrable (freq L) heights :=
  tail_integrable L.finite L.nn

theorem freq_mean (L : Law) : (∫ t, freq L t ∂heights) = mean L :=
  tail_integral L.finite L.nn

theorem int_layer (L : Law) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Integrable (fun t => layer (freq L t) s r) heights := by
  have a := (freq_int L).mul_const (s+r)
  apply a.mono'
  · exact (aemeasurable_const.min a.aemeasurable).aestronglyMeasurable
  refine Eventually.of_forall (fun t => ?_)
  dsimp only [layer]
  rw [Real.norm_of_nonneg (le_min hs (mul_nonneg (freq_range L t).1 (add_nonneg hs hr)))]
  exact min_le_right _ _

def online (L : Law) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, k+1 => ∫ x, max (x+online L n k) (online L n (k+1)) ∂L.μ

theorem online_nonnegative (L : Law) (n k : ℕ) : 0 ≤ online L n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [online]
      exact integral_nonneg (fun _ => (ih (k+1)).trans (le_max_right _ _))

theorem online_mono (L : Law) (n k : ℕ) : online L n k ≤ online L n (k+1) := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    cases k with
    | zero => exact online_nonnegative L (n+1) 1
    | succ k =>
      simp only [online]
      apply integral_mono
      · exact (L.finite.add (integrable_const _)).sup (integrable_const _)
      · exact (L.finite.add (integrable_const _)).sup (integrable_const _)
      intro x
      exact max_le_max (add_le_add le_rfl (ih k)) (ih (k+1))

theorem online_full (L : Law) (n k : ℕ) (h : n ≤ k) :
    online L n k = n*mean L := by
  induction n generalizing k with
  | zero => simp [online]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [online,ih k (by omega),ih (k+1) (by omega)]
      have a : (fun x : ℝ => max (x+n*mean L) (n*mean L)) =ᵐ[L.μ]
          fun x => x+n*mean L := by
        filter_upwards [L.nn] with x hx
        exact max_eq_left (le_add_of_nonneg_left hx)
      rw [integral_congr_ae a,integral_add L.finite (integrable_const _),integral_const,
        measureReal_univ_eq_one,one_smul, Nat.cast_succ]
      unfold mean
      ring

/-- A layer-wise decision with masses s and r cannot beat the optimal
Bellman step. The price is the nonnegative difference between continuations. -/
theorem row_value (L : Law) (n k : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (∫ t, layer (freq L t) s r ∂heights) +
         s*online L n k + r*online L n (k+1) ≤ (s+r)*online L (n+1) (k+1) := by
  let A := online L n k
  let B := online L n (k+1)
  let d := B-A
  have hd : 0 ≤ d := sub_nonneg.mpr (online_mono L n k)
  let Y := fun x : ℝ => max x d
  let Z := fun _ : ℝ => d
  have hi : Integrable Y L.μ := L.finite.sup (integrable_const _)
  have hz : Integrable Z L.μ := integrable_const _
  have hn : 0 ≤ᵐ[L.μ] Y := Eventually.of_forall (fun _ => hd.trans (le_max_right _ _))
  have hm : 0 ≤ᵐ[L.μ] Z := Eventually.of_forall (fun _ => hd)
  have layers : ∀ t, layer (freq L t) s r + r*tail L Z t ≤ (s+r)*tail L Y t := by
    intro t
    by_cases h : t < d
    · have a : {x | t < Y x} = univ := eq_univ_of_forall (fun x => h.trans_le (le_max_right x d))
      have b : {x | t < Z x} = univ := eq_univ_of_forall (fun _ => h)
      unfold tail
      rw [a,b,measureReal_univ_eq_one,mul_one,mul_one]
      exact add_le_add (min_le_left _ _) le_rfl
    · have b : {x | t < Z x} = ∅ := by ext x; simp [Z,h]
      have a : freq L t ≤ tail L Y t := by
        exact measureReal_mono (μ := L.μ) (fun x hx => lt_of_lt_of_le hx (le_max_left x d))
      rw [show tail L Z t = 0 by simp only [tail,b,measureReal_empty],mul_zero,add_zero]
      apply le_trans (min_le_right _ _)
      rw [mul_comm (s+r)]
      exact mul_le_mul_of_nonneg_right a (add_nonneg hs hr)
  have rel := integral_mono
      ((int_layer L hs hr).add ((tail_integrable hz hm).const_mul r))
      ((tail_integrable hi hn).const_mul (s+r)) layers
  simp only [Pi.add_apply] at rel
  rw [integral_add (int_layer L hs hr) ((tail_integrable hz hm).const_mul r),
      integral_const_mul,integral_const_mul,tail_integral hz hm,tail_integral hi hn] at rel
  have ev : (∫ x, Z x ∂L.μ) = d := by simp [Z]
  have eq : online L (n+1) (k+1) = (∫ x, Y x ∂L.μ) + A := by
    rw [online]
    have ee : (fun x : ℝ => max (x+online L n k) (online L n (k+1))) =
        (fun x => Y x + A) := by
      funext x
      dsimp only [Y,d,A,B]
      rw [← max_add_add_right, sub_add_cancel]
    rw [ee,integral_add hi (integrable_const _)]
    simp
  rw [ev] at rel
  rw [eq]
  change (∫ t, layer (freq L t) s r ∂heights) + s*A + r*B ≤ _
  change (∫ t, layer (freq L t) s r ∂heights) + r*(B-A) ≤ _ at rel
  linarith only [rel]

end
end Prophet58
