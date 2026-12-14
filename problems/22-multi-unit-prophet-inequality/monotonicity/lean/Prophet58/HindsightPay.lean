import Prophet58.Hindsight
import Prophet58.Online

/-! Evaluate the offline maximum under the actual product measure. -/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Function Filter

theorem count_meas (n : ℕ) :
    Measurable (fun z : Word n × ℝ => count n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun z : Word (n+1) × ℝ => count n (rest z.1) z.2) :=
      ih.comp (((rest_meas n).comp measurable_fst).prodMk measurable_snd)
    exact Measurable.ite (measurableSet_lt measurable_snd ((first_meas n).comp measurable_fst))
      (h.add measurable_const) h

theorem curve_meas (n k : ℕ) :
    Measurable (fun z : Word n × ℝ => curve n k z.1 z.2) := by
  have c : Measurable (fun j : ℕ => ((min k j : ℕ) : ℝ)) := measurable_of_countable _
  exact c.comp (count_meas n)

theorem curve_nn {n : ℕ} (w : Word n) (k : ℕ) (x : ℝ) :
    0 ≤ curve n k w x := Nat.cast_nonneg _

variable (L : Law)

theorem integrable_count (n k : ℕ) (x : ℝ) :
    Integrable (fun w => curve n k w x) (draws L n) := by
  have h : Measurable (fun w => curve n k w x) :=
    (curve_meas n k).comp (measurable_id.prodMk measurable_const)
  apply (integrable_const (μ := draws L n) (k:ℝ)).mono' h.aestronglyMeasurable
  refine Eventually.of_forall (fun w => ?_)
  rw [Real.norm_of_nonneg (curve_nn w k x)]
  exact Nat.cast_le.mpr (min_le_left _ _)

theorem bernoulli (x a b : ℝ) :
    (∫ y, if x < y then a else b ∂L.μ) = freq L x*a + (1-freq L x)*b := by
  have e : (fun y => if x < y then a else b) =
      fun y => (Ioi x).indicator (fun _ => a-b) y + b := by
    funext y
    by_cases h : x < y <;> simp [h,indicator]
  rw [e,integral_add ((integrable_const _).indicator measurableSet_Ioi) (integrable_const _),
    integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  change freq L x * (a-b)+b = _
  ring

theorem expect_count (n k : ℕ) (x : ℝ) :
    (∫ w, curve n k w x ∂draws L n) = Beta.capped (freq L x) n k := by
  induction n generalizing k with
  | zero => simp [curve,count,Beta.capped]
  | succ n ih =>
    cases k with
    | zero => simp [curve,Beta.capped]
    | succ k =>
      rw [disintegrate L (integrable_count L (n+1) (k+1) x),Beta.capped,← bernoulli L x]
      apply integral_congr_ae
      refine Eventually.of_forall (fun y => ?_)
      simp only [curve_first,head_join,rest_join]
      split
      · rw [integral_add (integrable_const _) (integrable_count L n k x),integral_const,
          measureReal_univ_eq_one,one_smul,ih]
      · rw [ih]

theorem offline (n k : ℕ) : (∫ w, top n k w ∂draws L n) = prophet L n k := by
  let f := curve n k
  have j : Integrable (uncurry f) ((draws L n).prod heights) := by
    apply (integrable_prod_iff (curve_meas n k).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun w => (curve_int w k).1),?_⟩
    have e : (fun w => ∫ t, ‖curve n k w t‖ ∂heights) = top n k := by
      funext w
      simp only [Real.norm_of_nonneg (curve_nn w k _)]
      exact (curve_int w k).2
    rw [e]
    exact top_int L n k
  have e : top n k = fun w => ∫ t, f w t ∂heights := by
    funext w
    exact (curve_int w k).2.symm
  rw [e,integral_integral_swap j]
  exact integral_congr_ae (Eventually.of_forall fun x => expect_count L n k x)

def guarantee (k n : ℕ) := sInf (range fun D : Law =>
  sSup (rewards D n k) / (∫ w, top n k w ∂draws D n))

theorem same (n k : ℕ) : guarantee k n = val k n := by
  unfold guarantee val
  apply congrArg sInf
  apply congrArg (fun f : Law → ℝ => range f)
  funext D
  rw [offline,(optimal D n k).csSup_eq]

end
end Prophet58.IID
