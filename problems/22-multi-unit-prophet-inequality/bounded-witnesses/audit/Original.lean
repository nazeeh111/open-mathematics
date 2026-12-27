import Prophet58.HeightExplicit

/-! An independent application to the original infima. Strict separation
can always be tested by an ordinary finite equal-mass input. The second
result applies this to the existing finite reduction. The last result
compares one sample simultaneously with all shorter laws, with a
separate random seed space allowed at each horizon. -/
namespace Prophet58.Height.Audit
noncomputable section
attribute [local irreducible] Skew.residual
set_option maxHeartbeats 1100000
open MeasureTheory Threshold IID

variable {k t : ℕ}

theorem sample_iff (hk : 1 ≤ k) (ht : k ≤ t) :
    ratioInf k (t+1) < ratioInf k t ↔
    ∃ D : Sample, score k (t+1) D.law < ratioInf k t := by
  constructor
  · intro step
    let δ := ratioInf k t - ratioInf k (t+1)
    let n : ℝ := ↑(t+1:ℕ)
    let a : ℝ := ↑((t+1).choose (k+1))
    have hd : 0 < δ := sub_pos.mpr step
    have hn : 0 < n := by unfold n; positivity
    have ha : 0 ≤ a := by unfold a; positivity
    let B := 1 + a/(n*δ)
    have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    have hp := zero_lt_one.trans_le hb
    have u : B ≤ B^k := by
      calc
        B = B^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hb hk
    have h : error k (t+1) B < δ := by
      change a / (n * B^k) < δ
      rw [div_lt_iff₀ (by positivity)]
      calc
        a < B * (n*δ) := (div_lt_iff₀ (mul_pos hn hd)).mp
          (show a/(n*δ) < B from lt_add_of_pos_left _ zero_lt_one)
        _ ≤ B^k * (n*δ) := mul_le_mul_of_nonneg_right u (mul_pos hn hd).le
        _ = δ * (n * B^k) := by ring
    obtain ⟨D,_,d⟩ := witness hk ht hb h
    exact ⟨D,d⟩
  rintro ⟨D,d⟩
  exact (score_bounds hk (Nat.le_succ_of_le ht) D.law).1.trans_lt d

theorem strict_reduction :
    (∀ k t : ℕ, 1 ≤ k → k ≤ t → ratioInf k (t+1) < ratioInf k t) ↔
      (∀ k t : ℕ, 1 ≤ k → k ≤ t →
        (⟨k,t+1-k⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual →
          ∃ D : Sample, score k (t+1) D.law < ratioInf k t) := by
  constructor
  · intro step i j h g _
    exact (sample_iff h g).mp (step i j h g)
  intro test i j h g
  by_cases a : (⟨i,j+1-i⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual
  · exact (sample_iff h g).mpr (test i j h g a)
  exact skew_outside h g a

theorem direct_two {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω')
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (ht : 2 ≤ t) :
    (∃ D : Sample, (∀ᵐ x ∂D.law.μ, x ≤ 7*((t:ℝ)+1)^2 * mean D.law) ∧
      ∀ L : Law,
        sSup (seededRewards ν D.law (t+1) 2) /
          (∫ x, sSup (topKSums x 2) ∂draws D.law (t+1)) <
        sSup (seededRewards ν' L t 2) /
          (∫ x, sSup (topKSums x 2) ∂draws L t)) ∧
    ¬ ∃ L : Law,
        sSup (seededRewards ν' L t 2) /
          (∫ x, sSup (topKSums x 2) ∂draws L t) ≤ seededValue ν 2 (t+1) := by
  obtain ⟨D,b,d⟩ := two_explicit ht
  have u := (score_bounds (by decide : 1 ≤ 2) (Nat.le_succ_of_le ht) D.law).1
  constructor
  · refine ⟨D,sample_within D b,?_⟩
    intro L
    rw [score_seeded,score_seeded]
    exact d.trans_le (score_bounds (by decide : 1 ≤ 2) ht L).1
  rintro ⟨L,h⟩
  rw [score_seeded,seeded_original] at h
  exact (not_le.mpr ((u.trans_lt d).trans_le (score_bounds (by decide : 1 ≤ 2) ht L).1)) h

end
end Prophet58.Height.Audit

#print axioms Prophet58.Height.Audit.sample_iff
#print axioms Prophet58.Height.Audit.strict_reduction
#print axioms Prophet58.Height.Audit.direct_two
