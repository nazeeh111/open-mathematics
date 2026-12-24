import Prophet58.PolarTree
import Prophet58.PolarAttain
import Prophet58.PolarGaussian
import Prophet58.PolarOriginal

/-! An upper test on all the charged root lines gives a sufficient
comparison of the two original infima. No sign condition on z is used. -/
namespace Prophet58.Polar
noncomputable section

theorem root_test (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    ∃ C : Calibration k m, ∀ (G : Charge C.p) (z : ℝ),
      (∀ x A, G.Bid m (k+1) (m+2) x A →
        x*(m+2:ℝ)-A + sumFee G.price C.t + z ≤ (k+1:ℝ)*(1-r)) →
      r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2) := by
  obtain ⟨C,h⟩ := original k m
  refine ⟨C,?_⟩
  intro G z ht
  have hg : z ≤ gain C G (IID.ratioInf (k+1) (k+m+3)) := by
    unfold gain
    rw [← G.dual m (k+1) (m+2) C.support.1.le C.support.2.le (by positivity) le_rfl]
    have hu : G.optimum m (k+1) (m+2) (m+2:ℝ) ≤
        (k+1:ℝ)*(1-IID.ratioInf (k+1) (k+m+3)) - sumFee G.price C.t - z := by
      apply G.optimum_le C.support.2.le
      intro x A hx
      linarith only [ht x A hx]
    linarith only [hu]
  apply le_trans _ (h G).2
  exact add_le_add le_rfl (min_le_min (div_le_div_of_nonneg_right hg (by positivity))
    (div_le_div_of_nonneg_right hg (by positivity)))

end
end Prophet58.Polar
