import Prophet58.Law
import Prophet58.Capped

/-! Online/prophet ratios for nonnegative probability measures. The
prophet is expressed by integrating the expected truncated binomial
count, and the value is the infimum over laws separately for each pair. -/

namespace Prophet58
noncomputable section
open MeasureTheory Set
open Beta

theorem unit_member : Nonempty Law := by
  refine ⟨⟨Measure.dirac 1, inferInstance, ?_, ?_, ?_⟩⟩
  · simp [Filter.EventuallyLE]
  · exact integrable_dirac
  · simp

theorem cap_cont (n k : ℕ) : Continuous (fun q => capped q n k) := by
  induction n generalizing k with
  | zero => exact continuous_const
  | succ n ih =>
    cases k with
    | zero => exact continuous_const
    | succ k =>
      simp only [capped]
      exact (continuous_id.mul (continuous_const.add (ih k))).add
        ((continuous_const.sub continuous_id).mul (ih (k+1)))

theorem cap_range {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n k : ℕ) :
    0 ≤ capped q n k ∧ capped q n k ≤ n*q := by
  induction n generalizing k with
  | zero => simp [capped]
  | succ n ih =>
    cases k with
    | zero =>
      rw [capped]
      exact ⟨le_rfl,mul_nonneg (by positivity) hq⟩
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      have hp := sub_nonneg.mpr hq'
      rw [capped,Nat.cast_succ]
      constructor
      · exact add_nonneg (mul_nonneg hq (add_nonneg zero_le_one h1.1))
          (mul_nonneg hp h2.1)
      · linarith only [mul_le_mul_of_nonneg_left h1.2 hq,
                       mul_le_mul_of_nonneg_left h2.2 hp]

theorem cap_ge {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n k : ℕ) :
    q ≤ capped q (n+1) (k+1) := by
  rw [capped]
  have hu := mul_nonneg hq (cap_range hq hq' n k).1
  have hv := mul_nonneg (sub_nonneg.mpr hq') (cap_range hq hq' n (k+1)).1
  linarith only [hu,hv]

def prophet (L : Law) (n k : ℕ) : ℝ :=
  ∫ t, capped (freq L t) n k ∂heights

theorem prophet_integrable (L : Law) (n k : ℕ) :
    Integrable (fun t => capped (freq L t) n k) heights := by
  apply ((freq_int L).const_mul (n:ℝ)).mono'
  · exact (cap_cont n k).comp_aestronglyMeasurable (freq_int L).aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun t => ?_)
  have h := cap_range (freq_range L t).1 (freq_range L t).2 n k
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem prophet_max (L : Law) (n k : ℕ) : prophet L n k ≤ n*mean L := by
  rw [← freq_mean,← integral_const_mul]
  apply integral_mono (prophet_integrable L n k) ((freq_int L).const_mul (n:ℝ))
  intro t
  exact (cap_range (freq_range L t).1 (freq_range L t).2 n k).2

theorem prophet_min (L : Law) (n k : ℕ) : mean L ≤ prophet L (n+1) (k+1) := by
  rw [← freq_mean]
  apply integral_mono (freq_int L) (prophet_integrable L (n+1) (k+1))
  intro t
  exact cap_ge (freq_range L t).1 (freq_range L t).2 n k

def val (k n : ℕ) : ℝ :=
  sInf (range fun L => online L n k / prophet L n k)

theorem val_lower {z : ℝ} {k n : ℕ}
    (h : ∀ L, z ≤ online L n k / prophet L n k) : z ≤ val k n := by
  apply le_csInf
  · obtain ⟨x⟩ := unit_member
    exact ⟨_,x,rfl⟩
  · rintro _ ⟨L,rfl⟩
    exact h L

theorem val_upper (L : Law) (n k : ℕ) :
    val (k+1) (n+1) ≤ online L (n+1) (k+1) / prophet L (n+1) (k+1) := by
  apply csInf_le _ (mem_range_self L)
  refine ⟨0, ?_⟩
  rintro _ ⟨L,rfl⟩
  exact div_nonneg (online_nonnegative L _ _) ((show 0 ≤ mean L from L.positive.le).trans
    (prophet_min L _ _))

end
end Prophet58
