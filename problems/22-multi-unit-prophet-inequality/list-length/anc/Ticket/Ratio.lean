import Ticket.Single
import Prophet58.HeightLaw

/-! Bounds on the original ratio and a prescribed number of equiprobable
observations in the law, with repetitions allowed. -/
namespace Prophet58.Ticket
noncomputable section
open Set IID Height Threshold MeasureTheory

variable {k s t : ℕ} {ε : ℝ}
set_option maxHeartbeats 1200000

theorem prophet_pos (L : Law) (hk : 1 ≤ k) (hs : k ≤ s) :
    0 < prophet L s k := by
  cases k with
  | zero => omega
  | succ k =>
    cases s with
    | zero => omega
    | succ s => exact L.positive.trans_le (prophet_min L s k)

theorem identity (L : Law) (hk : 1 ≤ k) (hs : k ≤ s) :
    score k s L * prophet L s k = online L s k := by
  rw [score_eq hs,div_mul_cancel₀ _ (prophet_pos L hk hs).ne']

theorem score_le (L : Law) (n : ℕ) (hk : 1 ≤ k) (hs : k ≤ s) (he : 0 ≤ ε)
    (h : (1-ε)*prophet L s k ≤ prophet (sample L n).law s k) :
    score k s (sample L n).law ≤ score k s L + ε := by
  let Z := (sample L n).law
  have pos := prophet_pos L hk hs
  have y : 0 ≤ score k s Z := by
    rw [score_eq hs]
    exact div_nonneg (online_nonnegative _ _ _) (prophet_pos Z hk hs).le
  have d := mul_le_mul_of_nonneg_left h y
  rw [identity Z hk hs] at d
  have a := d.trans (online_le L n s k)
  rw [← identity L hk hs] at a
  have b := mul_le_mul_of_nonneg_right (score_bounds hk hs Z).2 (mul_nonneg he pos.le)
  exact le_of_mul_le_mul_right (by linarith only [a,b]) pos

theorem multi_score (L : Law) (n : ℕ) (hk : 2 ≤ k) (hs : k < s) :
    score k s (sample L n).law ≤ score k s L + (s:ℝ)^2/2*(1/((n:ℝ)+1))^2 :=
  score_le L n (by omega) hs.le (by positivity) (multi_reward L n hk hs)

theorem first_score (L : Law) (n : ℕ) (hs : 2 ≤ s) (h : s ≤ n+1) :
    score 1 s (sample L n).law ≤ score 1 s L + (s:ℝ)*(1/((n:ℝ)+1)) := by
  apply score_le L n (by decide) (by omega) (by positivity)
  obtain ⟨m,g⟩ := Nat.exists_eq_add_of_le hs
  rw [show s = m+2 by omega]
  exact one_reward L n m (by omega)

def beats (k t count : ℕ) :=
  ∃ D : Sample, D.size = count ∧ score k (t+1) D.law < ratioInf k t

theorem empirical (n : ℕ) (ht : k ≤ t)
    (test : ∀ L, score k (t+1) (sample L n).law ≤ score k (t+1) L + ε)
    (gap : ε < ratioInf k t - ratioInf k (t+1)) :
    beats k t (n+1) := by
  by_contra bad
  have h : ratioInf k t - ε ≤ ratioInf k (t+1) := by
    rw [original (Nat.le_succ_of_le ht)]
    apply val_lower
    intro L
    rw [← score_eq (Nat.le_succ_of_le ht)]
    have u : ratioInf k t ≤ score k (t+1) (sample L n).law :=
      le_of_not_gt fun v => bad ⟨sample L n,rfl,v⟩
    linarith only [test L,u]
  linarith only [h,gap]

theorem multi_test (hk : 2 ≤ k) (ht : k ≤ t) {l : ℕ} (hl : 0 < l)
    (gap : (t+1:ℝ)^2/2*(1/(l:ℝ))^2 < ratioInf k t - ratioInf k (t+1)) :
    beats k t l := by
  cases l with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at gap
    have test (L : Law) := multi_score L n hk (Nat.lt_succ_of_le ht)
    simp only [Nat.cast_succ] at test
    exact empirical n ht test gap

theorem first_test (ht : 1 ≤ t) {l : ℕ} (hl : t+1 ≤ l)
    (gap : (t+1:ℝ)*(1/(l:ℝ)) < ratioInf 1 t - ratioInf 1 (t+1)) :
    beats 1 t l := by
  cases l with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at gap
    have test (L : Law) := first_score L n (by omega : 2 ≤ t+1) hl
    simp only [Nat.cast_succ] at test
    exact empirical n ht test gap

theorem randomized {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {l : ℕ} (h : beats k t l) :
    ∃ D : Sample, D.size = l ∧
      sSup (seededRewards ν D.law (t+1) k) /
        (∫ x, sSup (topKSums x k) ∂draws D.law (t+1)) <
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F t k) / (∫ x, sSup (topKSums x k) ∂draws F t)) := by
  obtain ⟨D,z,e⟩ := h
  refine ⟨D,z,?_⟩
  rw [score_seeded]
  change score k (t+1) D.law < seededValue ν' k t
  rw [seeded_original]
  exact e

end
end Prophet58.Ticket
