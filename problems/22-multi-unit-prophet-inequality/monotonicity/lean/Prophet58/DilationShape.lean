import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A criterion for nonnegativity with equal endpoint values.
The second derivative can only change sign from negative to positive. -/
namespace Prophet58.Dilation
noncomputable section
open Real Set

theorem single_turn {f d r : ℝ → ℝ}
    (c : Continuous f) (h : ∀ x, 0 < x → HasDerivAt f (d x) x)
    (g : ∀ x, 0 < x → HasDerivAt d (r x) x)
    (l : f 0 = 0) (u : f 1 = 0) (e : d 1 = 0)
    (s : ∀ a b, 0 < a → a < b → 0 < r a → 0 ≤ r b)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ f x := by
  rcases hx.1.eq_or_lt with p|p
  · rw [← p,l]
  rcases hx.2.eq_or_lt with q|q
  · rw [q,u]
  by_contra! neg
  obtain ⟨y,hy,ay⟩ := exists_hasDerivAt_eq_slope f d p c.continuousOn
    (fun t ht => h t ht.1)
  obtain ⟨z,hz,az⟩ := exists_hasDerivAt_eq_slope f d q c.continuousOn
    (fun t ht => h t (p.trans ht.1))
  have yn : d y < 0 := by
    rw [ay,l,sub_zero,sub_zero]
    exact div_neg_of_neg_of_pos neg p
  have zp : 0 < d z := by
    rw [az,u]
    exact div_pos (sub_pos.mpr neg) (sub_pos.mpr q)
  have yz := hy.2.trans hz.1
  have z0 := p.trans hz.1
  obtain ⟨a,ha,ga⟩ := exists_hasDerivAt_eq_slope d r yz
    (fun t ht => (g t (hy.1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => g t (hy.1.trans ht.1))
  obtain ⟨b,hb,gb⟩ := exists_hasDerivAt_eq_slope d r hz.2
    (fun t ht => (g t (z0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => g t (z0.trans ht.1))
  have ap : 0 < r a := by
    rw [ga]
    exact div_pos (sub_pos.mpr (yn.trans zp)) (sub_pos.mpr yz)
  have bn : r b < 0 := by
    rw [gb,e]
    exact div_neg_of_neg_of_pos (sub_neg.mpr zp) (sub_pos.mpr hz.2)
  exact not_lt_of_ge (s a b (hy.1.trans ha.1) (ha.2.trans hb.1) ap) bn

def psi (x : ℝ) := 1-x+x*log x

theorem psi_continuous : Continuous psi :=
  (continuous_const.sub continuous_id').add continuous_mul_log

theorem psi_deriv {x : ℝ} (h : 0 < x) : HasDerivAt psi (log x) x := by
  convert ((hasDerivAt_id' x).const_sub (1:ℝ)).add (hasDerivAt_mul_log h.ne') using 1
  ring

theorem psi_nonneg {x : ℝ} (h : 0 < x) : 0 ≤ psi x := by
  have v := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at v
  have l := mul_le_mul_of_nonneg_left v h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at l
  unfold psi
  linarith only [l]

end
end Prophet58.Dilation
