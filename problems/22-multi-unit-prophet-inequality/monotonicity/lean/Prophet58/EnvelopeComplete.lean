import Prophet58.EnvelopePair
import Prophet58.Seed

/-! Every pair of horizons beyond capacity admits a simultaneous
three-point obstruction, with an explicit positive reward difference.
Both ratios here are for individual laws. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Set Threshold MeasureTheory IID

def gainBound (k n N : ℕ) (c : ℝ) := c*(1-((n:ℝ)-k)/(N-k:ℝ))/2

variable {k n N : ℕ} {δ : ℝ}

theorem gain_pos (hn : k < n) (hN : n < N) (d : Mass) :
    0 < gainBound k n N d.c := by
  have a : (k:ℝ) < n := by exact_mod_cast hn
  have b : (n:ℝ) < N := by exact_mod_cast hN
  have r : ((n:ℝ)-k)/(N-k:ℝ) < 1 := by
    rw [div_lt_iff₀ (sub_pos.mpr (a.trans b))]
    linarith only [b]
  exact div_pos (mul_pos d.pos (sub_pos.mpr r)) (by norm_num)

theorem simultaneous (hk : 1 ≤ k) (hn : k < n) (hN : n < N) (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      (∃ G : Output, Eligible k n N d G.law) ∧
      0 < gainBound k n N d.c ∧
      ∀ F, Eligible k n N d F →
        online d.law n k + gainBound k n N d.c ≤ online F N k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = k+m+2 := ⟨n-k-2,by omega⟩
  obtain ⟨M,rfl⟩ : ∃ M : ℕ, N = k+M+2 := ⟨N-k-2,by omega⟩
  obtain ⟨d,small,one,g,z⟩ := uniform k (show m < M by omega) hd
  refine ⟨d,small,one,g,gain_pos hn hN d,?_⟩
  intro F e
  have r : (((k+m+2:ℕ):ℝ)-(k+1:ℕ))/(((k+M+2:ℕ):ℝ)-(k+1:ℕ)) = rate m M := by
    unfold rate
    push_cast
    congr 1 <;> ring
  rw [gainBound,r]
  exact z F e

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def individual (F : Law) (n k : ℕ) :=
  sSup (seededRewards ν F n k) / (∫ w, sSup (topKSums w k) ∂draws F n)

theorem individual_eq (F : Law) (hn : k ≤ n) :
    individual ν F n k = online F n k / prophet F n k := by
  rw [individual,(seeded_optimal ν F n k).csSup_eq,original_prophet F hn]

theorem actual (hk : 1 ≤ k) (hn : k < n) (hN : n < N) (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      (∃ G : Output, Eligible k n N d G.law) ∧
      ∀ F, Eligible k n N d F → individual ν d.law n k < individual ν F N k := by
  obtain ⟨d,small,one,witness,pos,bound⟩ := simultaneous hk hn hN hd
  refine ⟨d,small,one,witness,?_⟩
  intro F e
  have hp : 0 < prophet d.law n k := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact d.law.positive.trans_le (prophet_min d.law j k)
  rw [individual_eq ν d.law hn.le,individual_eq ν F (hn.trans hN).le,
     e.2.1,div_lt_div_iff_of_pos_right hp]
  exact (lt_add_of_pos_right _ pos).trans_le (bound F e)

/-- No map with this calibration can decrease every individual ratio. -/
theorem no_map (hk : 1 ≤ k) (hn : k < n) (hN : n < N) :
    ¬ ∃ T : Law → Law,
      (∀ d : Mass, Eligible k n N d (T d.law)) ∧
      ∀ F, individual ν (T F) N k ≤ individual ν F n k := by
  rintro ⟨T,a,b⟩
  obtain ⟨d,_,_,_,hit⟩ := actual ν hk hn hN zero_lt_one
  exact (not_le.mpr (hit _ (a d))) (b _)

end
end Prophet58.CurveTransfer
