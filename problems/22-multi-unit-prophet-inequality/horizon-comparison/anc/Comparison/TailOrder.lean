import Prophet58.BoundarySeparator

/-!
How much of a power moment lies in the upper tail?

The base density is proportional to x^k (1-x)^(m+j).
Weighting by the j-th power of the odds moves j factors from
the second exponent to the first. At a fixed upper tail mass
the fraction of the moment in that tail decreases when either
budget increases. No cutoff needs to be computed between corners.
-/
namespace Prophet58.Share
noncomputable section
open Set MeasureTheory Threshold Calibration
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

variable {k m j K M : ℕ} {p q x : ℝ}

theorem shifted (k m j : ℕ) (x p : ℝ) :
    Beta.dens k (m+j) x * p^j =
      Beta.dens k m x * (p*(1-x))^j := by
  unfold Beta.dens
  rw [pow_add,mul_pow]
  ring

theorem plain (k m j : ℕ) (x p : ℝ) :
    Beta.dens (k+j) m x * (1-p)^j =
      Beta.dens k m x * (x*(1-p))^j := by
  unfold Beta.dens
  rw [pow_add,mul_pow]
  ring

theorem turn (k m j : ℕ) (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (∫ x in p..q, Beta.dens k (m+j) x) * p^j ≤
      (∫ x in p..q, Beta.dens (k+j) m x) * (1-p)^j := by
  have a := (dens_cont k (m+j)).mul (continuous_const (y:=p^j))
  have b := (dens_cont (k+j) m).mul (continuous_const (y:=(1-p)^j))
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  rcases le_total p q with e|e
  · apply intervalIntegral.integral_mono_on e (a.intervalIntegrable _ _)
      (b.intervalIntegrable _ _)
    intro x hx
    rw [shifted,plain]
    have f : x ∈ unit := ⟨hp.1.trans hx.1,hx.2.trans hq.2⟩
    have g : p*(1-x) ≤ x*(1-p) := by linarith only [hx.1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hp.1 (sub_nonneg.mpr f.2)) g _) (weight_pos _ _ f)
  rw [intervalIntegral.integral_symm q p,intervalIntegral.integral_symm q p,neg_le_neg_iff]
  apply intervalIntegral.integral_mono_on e (b.intervalIntegrable _ _)
    (a.intervalIntegrable _ _)
  intro x hx
  rw [shifted,plain]
  have f : x ∈ unit := ⟨hq.1.trans hx.1,hx.2.trans hp.2.le⟩
  have g : x*(1-p) ≤ p*(1-x) := by linarith only [hx.2]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg f.1 (sub_nonneg.mpr hp.2.le)) g _) (weight_pos _ _ f)

theorem difference (k m : ℕ) (p q : ℝ) :
    betaTail k m p - betaTail k m q =
      Beta.norm k m * (∫ x in p..q, Beta.dens k m x) := by
  have a := dens_cont k m
  unfold betaTail
  rw [← intervalIntegral.integral_add_adjacent_intervals (a.intervalIntegrable p q)
    (a.intervalIntegrable q 1)]
  ring

def low (k m j : ℕ) (p : ℝ) := Beta.norm k (m+j)*(1-p)^j
def high (k m j : ℕ) (p : ℝ) := Beta.norm (k+j) m*p^j

theorem tangent (k m j : ℕ) (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    high k m j p * (betaTail k (m+j) p - betaTail k (m+j) q) ≤
      low k m j p * (betaTail (k+j) m p - betaTail (k+j) m q) := by
  rw [difference,difference,high,low]
  have a := mul_le_mul_of_nonneg_left (turn k m j hp hq)
    (mul_pos (norm_pos k (m+j)) (norm_pos (k+j) m)).le
  linarith only [a]

theorem select_step (k m : ℕ) (p : ℝ) :
    ((k:ℝ)+m+2)*(betaTail (k+1) m p - betaTail k m p) =
      Beta.norm (k+1) m * Beta.dens (k+1) (m+1) p := by
  apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
  rw [mul_left_comm,Affine.next_selection]
  linarith only [congrArg (fun r => r*Beta.dens (k+1) (m+1) p) (Beta.left_coeff k m)]

theorem reject_step (k m : ℕ) (p : ℝ) :
    ((k:ℝ)+m+2)*(betaTail k m p - betaTail k (m+1) p) =
      Beta.norm k (m+1) * Beta.dens (k+1) (m+1) p := by
  apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
  rw [mul_left_comm,Affine.next_rejection]
  linarith only [congrArg (fun r => r*Beta.dens (k+1) (m+1) p) (Beta.coefficient k m)]

theorem linked (k m j : ℕ) (p : ℝ) :
    p^j * Beta.dens (k+1) (m+j+1) p =
      (1-p)^j * Beta.dens (k+j+1) (m+1) p := by
  rw [show m+j+1=m+1+j by omega,show k+j+1=k+1+j by omega]
  unfold Beta.dens
  rw [pow_add (1-p) (m+1) j,pow_add p (k+1) j]
  ring

theorem select_contact (k m j : ℕ) (p : ℝ) :
    high (k+1) m j p * (betaTail (k+1) (m+j) p - betaTail k (m+j) p) =
      low (k+1) m j p * (betaTail (k+1+j) m p - betaTail (k+j) m p) := by
  apply mul_left_cancel₀ (show (k:ℝ)+((m+j:ℕ):ℝ)+2 ≠ 0 by positivity)
  rw [mul_left_comm,select_step,
    show (k:ℝ)+((m+j:ℕ):ℝ)+2=((k+j:ℕ):ℝ)+m+2 by push_cast; ring,
    mul_left_comm (((k+j:ℕ):ℝ)+m+2),show k+1+j=k+j+1 by omega,select_step]
  unfold high low
  rw [show k+1+j=k+j+1 by omega]
  linarith only [congrArg (fun z => Beta.norm (k+1) (m+j)*Beta.norm (k+j+1) m*z)
    (linked k m j p)]

theorem reject_contact (k m j : ℕ) (p : ℝ) :
    high k (m+1) j p * (betaTail k (m+j) p - betaTail k (m+1+j) p) =
      low k (m+1) j p * (betaTail (k+j) m p - betaTail (k+j) (m+1) p) := by
  apply mul_left_cancel₀ (show (k:ℝ)+((m+j:ℕ):ℝ)+2 ≠ 0 by positivity)
  rw [show m+1+j=m+j+1 by omega,mul_left_comm,reject_step,
    show (k:ℝ)+((m+j:ℕ):ℝ)+2=((k+j:ℕ):ℝ)+m+2 by push_cast; ring,
    mul_left_comm (((k+j:ℕ):ℝ)+m+2),reject_step]
  unfold high low
  rw [show m+1+j=m+j+1 by omega]
  linarith only [congrArg (fun z => Beta.norm k (m+j+1)*Beta.norm (k+j) (m+1)*z)
    (linked k m j p)]

end
end Prophet58.Share
