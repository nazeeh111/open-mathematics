import Prophet58.VirtualPay

/-! The additive problem over all laws bounded by one. Zero is included
explicitly since the ratio problem uses laws of positive mean. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold

open Filter

def bounded (L : Law) := ∀ᵐ x ∂L.μ, x ≤ 1

def gaps (k n : ℕ) (s : ℝ) :=
  insert (0:ℝ) ((fun L : Law => s*prophet L n k-online L n k) '' {L | bounded L})

def value (k n : ℕ) (s : ℝ) := sSup (gaps k n s)

theorem mean_le {L : Law} (h : bounded L) : mean L ≤ 1 := by
  have v := integral_mono_ae L.finite (integrable_const (μ := L.μ) (1:ℝ)) h
  simpa [mean] using v

variable {k n : ℕ} {s : ℝ}

theorem bounded_gaps (k n : ℕ) (hs : s ∈ unit) : BddAbove (gaps k n s) := by
  refine ⟨n,?_⟩
  rintro _ (rfl|⟨L,hL,rfl⟩)
  · exact Nat.cast_nonneg _
  have p := (prophet_max L n k).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (mean_le hL))
  exact (sub_le_self _ (online_nonnegative L n k)).trans
    ((mul_le_mul_of_nonneg_left p hs.1).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs.2))

theorem zero_le (k n : ℕ) (hs : s ∈ unit) : 0 ≤ value k n s :=
  le_csSup (bounded_gaps k n hs) (mem_insert _ _)

theorem test (k n : ℕ) (hs : s ∈ unit) {L : Law} (h : bounded L) :
    s*prophet L n k-online L n k ≤ value k n s :=
  le_csSup (bounded_gaps k n hs) (mem_insert_of_mem _ ⟨L,h,rfl⟩)

def fixed : Law := ⟨Measure.dirac 1, inferInstance, by simp [EventuallyLE],
  integrable_dirac, by simp⟩

theorem level_one {t : ℝ} (h : t < 1) : freq fixed t = 1 := by
  simp [freq,tail,fixed,measureReal_def,Measure.dirac_apply,indicator,h]

theorem level_zero {L : Law} (h : bounded L) {t : ℝ} (ht : 1 ≤ t) :
    freq L t = 0 := by
  have a : ∀ᵐ x ∂L.μ, ¬ t < x := h.mono fun _ hx => not_lt.mpr (hx.trans ht)
  have b : L.μ {x | t < x} = 0 := by
    simpa only [ae_iff,not_not] using a
  simp [freq,tail,measureReal_def,b]

theorem integral_one : (∫ t, freq fixed t ∂heights) = 1 := by
  rw [freq_mean]
  simp [mean,fixed]

end
end Prophet58.Regret
