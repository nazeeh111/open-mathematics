import Prophet58.Labels
import Prophet58.Payoff

/-! Beta transfer at the level of ratios of expectations and infima. -/

namespace Prophet58
noncomputable section
open MeasureTheory

variable {k m : ℕ} {t : Tree} {A : Functional} {r cap : ℝ} {f : ℝ → ℝ}

/-- A label allocation on a tree gives a bound on the optimal shorter
reward for every eligible law, with no assumption on the sign of the gain. -/
theorem split_reward (L : Law)
    (ht : Fits (k+1) (m+2) t)
    (hv : Valid (m+2:ℝ) cap f (m+2) (m+2:ℝ) t)
    (ha : Allocated m t A) (hp : Pooled k m r A) :
    (m+2:ℝ)*r*prophet L (k+m+2) (k+1) +
      mean L * (deficit t - cost (m+2) t)
      ≤ (m+2:ℝ)*online L (k+m+2) (k+1) := by
  obtain ⟨hint,hr⟩ := realized L ht hv
  have layers : ∀ x, (m+2:ℝ)*r * Beta.capped (freq L x) (k+m+2) (k+1) +
      freq L x * (deficit t - cost (m+2) t)
       ≤ shorter (m+2) (freq L x) (m+2) t := by
    intro x
    have low := beta_target ha hp (freq_range L x).1 (freq_range L x).2
    rw [mul_assoc ((m:ℝ)+2) r]
    exact (add_le_add low le_rfl).trans (coverage hv (freq_range L x).1)
  have i := (prophet_integrable L (k+m+2) (k+1)).const_mul ((m+2:ℝ)*r)
  have j := (freq_int L).mul_const (deficit t - cost (m+2) t)
  have h := (integral_mono (i.add j) hint layers).trans hr
  simp only [Pi.add_apply] at h
  rw [integral_add i j,integral_const_mul,integral_mul_const,freq_mean] at h
  unfold reserve at h
  rw [show k+1+(m+2)-1=k+m+2 by omega,sub_self,zero_mul,add_zero] at h
  exact h

theorem divide_gain {M z r : ℝ} {n k : ℕ}
    (L : Law) (hm : 0 < M)
    (h : M*r*prophet L (n+1) (k+1) + mean L*z ≤ M*online L (n+1) (k+1)) :
    r + min (z/(M*(n+1:ℝ))) (z/M) ≤ online L (n+1) (k+1) / prophet L (n+1) (k+1) := by
  let a := min (z/(M*(n+1:ℝ))) (z/M)
  have hp := prophet_min L n k
  have hm' : 0 < mean L := L.positive
  have hx := hm'.trans_le hp
  have hn : 0 < (n+1:ℝ) := by positivity
  have lo : a*M ≤ z := (le_div_iff₀ hm).mp (min_le_right _ _)
  have hi : a*(M*(n+1:ℝ)) ≤ z := (le_div_iff₀ (mul_pos hm hn)).mp (min_le_left _ _)
  have bound : (a*M)*prophet L (n+1) (k+1) ≤ z*mean L := by
    rcases le_total 0 a with pa | na
    · have hu := prophet_max L (n+1) (k+1)
      rw [Nat.cast_succ] at hu
      apply (mul_le_mul_of_nonneg_left hu (mul_nonneg pa hm.le)).trans
      linarith only [mul_le_mul_of_nonneg_right hi hm'.le]
    · exact (mul_le_mul_of_nonpos_left hp (mul_nonpos_of_nonpos_of_nonneg na hm.le)).trans
        (mul_le_mul_of_nonneg_right lo hm'.le)
  change r+a ≤ _
  rw [le_div_iff₀ hx]
  apply le_of_mul_le_mul_left _ hm
  linarith only [bound,h]

/-- This conclusion uses the original infimum over probability laws.
The minimum makes it valid even on an arbitrary allocation with negative gain. -/
theorem val_from_allocation
    (ht : Fits (k+1) (m+2) t)
    (hv : Valid (m+2:ℝ) cap f (m+2) (m+2:ℝ) t)
    (ha : Allocated m t A) (hp : Pooled k m r A) :
    let z := deficit t - cost (m+2) t
    r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ val (k+1) (k+m+2) := by
  dsimp only
  apply val_lower
  intro L
  have hd := divide_gain (k := k) (n := k+m+1) L
    (show 0 < (m+2:ℝ) by positivity) (split_reward L ht hv ha hp)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,show (k:ℝ)+m+1+1=k+m+2 by ring] at hd
  exact hd

/-- Put an arbitrary verified envelope into the same comparison. -/
theorem transfer {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {z : ℝ}
    (ht : Fits (k+1) (m+2) t)
    (hv : Valid (m+2:ℝ) cap f (m+2) (m+2:ℝ) t)
    (ha : Allocated m t A) (hp : Pooled k m r A)
    (e : Envelope (m+2) cap f g U) (hz : 0 ≤ z)
    (surplus : U (m+2) (m+2) + sumFee g t + z ≤ (k+1:ℝ)*(1-r)) :
    r + z/((m+2:ℝ)*(k+m+2:ℝ)) ≤ val (k+1) (k+m+2) := by
  have h1 := cost_le e hv (by simp)
  have h2 := (exact_masses ha ht hp).1
  have h3 : z ≤ deficit t-cost (m+2) t := by linarith only [surplus,h1,h2]
  have h4 : (m+2:ℝ) ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    nlinarith [show (0:ℝ) ≤ k by positivity,show (0:ℝ) ≤ m by positivity]
  have h5 : 0 < (m+2:ℝ) := by positivity
  apply le_trans _ (val_from_allocation ht hv ha hp)
  apply add_le_add le_rfl
  refine le_min (div_le_div_of_nonneg_right h3 (h5.le.trans h4)) ?_
  exact (div_le_div_of_nonneg_left hz h5 h4).trans (div_le_div_of_nonneg_right h3 h5.le)

end
end Prophet58
