import Prophet58.MarginOffer
import Prophet58.MarginTail
import Prophet58.AffineMass
import Prophet58.AffineBlend

/-! Clearing the positive denominators in the price of one hinge.
No rounding convention of a generator is needed for this implication. -/
namespace Prophet58.Margin.Offer
noncomputable section
open Affine.Grid Calibration
set_option maxHeartbeats 1200000

private theorem algebra {a b k m s z c u v x y : ℝ} (hb : 0 < b) (hm : 0 < m)
    (h : 1000*b*z + s*(P-a)*(k*P*b*(1-y)+m*a*b*(1-u)) ≤
         1000*b*c + s*(P-a)*(k*P*b*(1-x)+m*a*b*(1-v))) :
    z/S + m*(s/1000*(1-a/P))*(k/m*(x-y)-a/P*(u-v)) ≤ c/S := by
  rw [mul_sub (m*_),← mul_assoc _ (k/m),mul_right_comm m _ (k/m),mul_div_cancel₀ _ hm.ne']
  have t := Spos
  apply le_of_mul_le_mul_left _ (show 0 < 1000*b*S by positivity)
  norm_num [S,P] at h ⊢
  linarith only [h]

variable {k m a q s z c : ℕ}

theorem cost_ok (ha : a ≤ P) (hq : q ≤ P) (h : quoteTest k m a q s z c = true) :
    z/(S:ℝ) + (k+m+3:ℝ)*(s/1000*(1-a/(P:ℝ))) *
      call k (m+1) (a/(P:ℝ)) (q/(P:ℝ)) ≤ c/(S:ℝ) := by
  let j := m+1
  let d := den k j
  let f := den (k+1) j
  simp only [quoteTest,decide_eq_true_eq] at h
  have aux : 1000*(d:ℝ)*f*z + s*(↑(P-a:ℕ):ℝ) *
      ((k+1:ℝ)*P*d*filled (k+1) q j+(k+m+3:ℝ)*a*f*filled k a j)
      ≤ 1000*(d:ℝ)*f*c + s*(↑(P-a:ℕ):ℝ) *
      ((k+1:ℝ)*P*d*filled (k+1) a j+(k+m+3:ℝ)*a*f*filled k q j) := by
    exact_mod_cast h
  rw [Nat.cast_sub ha,exact_mass (k+1) j q hq, exact_mass (k+1) j a ha,
      exact_mass k j a ha,exact_mass k j q hq] at aux
  rw [call,Nat.cast_succ,show (k:ℝ)+(m+1)+2=k+m+3 by ring]
  simp only [polynomial_eq]
  apply algebra (mul_pos (positive_den k j) (positive_den (k+1) j)) (by positivity)
  change 1000*((d:ℝ)*f)*z + s*((P:ℝ)-a) *
      ((k+1:ℝ)*P*(d*f:ℝ)*(1-betaTail (k+1) j (q/(P:ℝ))) +
       (k+m+3:ℝ)*a*(d*f:ℝ)*(1-betaTail k j (a/(P:ℝ)))) ≤
    1000*((d:ℝ)*f)*c + s*((P:ℝ)-a) *
      ((k+1:ℝ)*P*(d*f:ℝ)*(1-betaTail (k+1) j (a/(P:ℝ))) +
       (k+m+3:ℝ)*a*(d*f:ℝ)*(1-betaTail k j (q/(P:ℝ))))
  change 1000*(d:ℝ)*f*z + s*((P:ℝ)-a) *
      ((k+1:ℝ)*P*d*(f*(1-betaTail (k+1) j (q/(P:ℝ))))+
       (k+m+3:ℝ)*a*f*(d*(1-betaTail k j (a/(P:ℝ))))) ≤
    1000*(d:ℝ)*f*c + s*((P:ℝ)-a) *
      ((k+1:ℝ)*P*d*(f*(1-betaTail (k+1) j (a/(P:ℝ))))+
       (k+m+3:ℝ)*a*f*(d*(1-betaTail k j (q/(P:ℝ))))) at aux
  linarith only [aux]

end
end Prophet58.Margin.Offer
