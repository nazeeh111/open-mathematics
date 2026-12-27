import Prophet58.HeightComplete
import Prophet58.HeightScale

/-! An explicit sufficient bound without a binomial coefficient. -/
namespace Prophet58.Height
noncomputable section
open IID Threshold Real MeasureTheory

variable {k t : ℕ} {a B C : ℝ}

theorem guarantee (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (hc : 0 < C) (ha : 0 ≤ a) (hu : a^2 ≤ k)
    (size : C*((t:ℝ)+1)^(k+2) ≤ a * (k+1).factorial * B^k)
    (drop : 1/(C*t)*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
        ratioInf k t - ratioInf k (t+1)) :
    Witness k t B := by
  apply witness hk ht hb
  have q := scale_lower hk ht ha hu hc
  have h : error k (t+1) B ≤ a / (C*((t:ℝ)+1)^2) := by
    rw [← Nat.cast_succ]
    exact binomial_bound (k:=k) (Nat.succ_pos t) hb hc (by rw [Nat.cast_succ]; exact size)
  exact h.trans_lt (q.trans_lt drop)

theorem small (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (range : k ≤ 4 ∨ t+1-k ≤ 17)
    (size : 400*((t:ℝ)+1)^(k+2) ≤ √(k:ℝ) * (k+1).factorial * B^k) :
    Witness k t B := by
  apply guarantee hk ht hb (by norm_num : (0:ℝ) < 400) (sqrt_nonneg (k:ℝ))
    (sq_sqrt (Nat.cast_nonneg k)).le size
  rcases range with u|u
  · exact outer_gap hk ht (Or.inl u)
  exact through_seventeen hk ht u

theorem large (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (range : 24245 ≤ t+1 ∨ 23603 ≤ t+1-k)
    (size : 10000*((t:ℝ)+1)^(k+2) ≤ √(k:ℝ) * (k+1).factorial * B^k) :
    Witness k t B :=
  guarantee hk ht hb (by norm_num : (0:ℝ) < 10000) (sqrt_nonneg (k:ℝ))
    (sq_sqrt (Nat.cast_nonneg k)).le size (skew_long hk ht range)

theorem two_explicit (ht : 2 ≤ t) : Witness 2 t (7*((t:ℝ)+1)^2) := by
  have hb : (1:ℝ) ≤ 7*((t:ℝ)+1)^2 := by
    nlinarith [(show 0 ≤ (t:ℝ) by positivity)]
  exact witness (by decide : 1 ≤ 2) ht hb ((quadratic ht).trans_lt (two_scaled ht))

theorem two_randomized {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (ht : 2 ≤ t) :
    ∃ D : Sample, Within (7*((t:ℝ)+1)^2) D.law ∧
      sSup (seededRewards ν D.law (t+1) 2) /
        (∫ x, sSup (topKSums x 2) ∂draws D.law (t+1)) < seededValue ν 2 t :=
  seeded ν (two_explicit ht)

end
end Prophet58.Height
