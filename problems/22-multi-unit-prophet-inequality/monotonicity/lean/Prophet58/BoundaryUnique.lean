import Prophet58.BoundarySeparator

/-! A single binomial cutoff, the signed geometric comparison and
its validity for every eligible shorter law. -/
namespace Prophet58.Geom
noncomputable section
open Set Calibration MeasureTheory

def separator (k m : ℕ) (r p : ℝ) : Prop :=
  p ∈ Ioo (0:ℝ) 1 ∧
  ((k:ℝ)+1)*(1-r) = ((m:ℝ)+2)*r*
    ∑ i ∈ Finset.range (k+1), p^i*(1-p)^(k+m+3-i)*((k+m+3).choose i:ℝ)

variable {k m : ℕ} {r p q : ℝ}

theorem separator_iff : separator k m r p ↔
    p ∈ Ioo (0:ℝ) 1 ∧ ((k:ℝ)+1)*(1-r) = ((m:ℝ)+2)*r*betaTail k (m+2) p := by
  rw [beta_binomial,short,sub_sub_cancel,show k+(m+2)+1=k+m+3 by omega]
  rfl

theorem unique (a : separator k m r p) (b : separator k m r q) : p = q := by
  obtain ⟨hp,h⟩ := separator_iff.mp a
  obtain ⟨hq,kq⟩ := separator_iff.mp b
  have hr : r ≠ 0 := by
    intro e
    rw [e,sub_zero,mul_one,mul_zero,zero_mul] at h
    exact (show 0 < (k:ℝ)+1 by positivity).ne' h
  have eq := mul_left_cancel₀ (mul_ne_zero (by positivity : (m:ℝ)+2 ≠ 0) hr)
    (h.symm.trans kq)
  rcases lt_trichotomy p q with lt|e|gt
  · exact False.elim ((tail_strict hp.1 lt hq.2 k (m+2)).ne eq.symm)
  · exact e
  exact False.elim ((tail_strict hq.1 gt hp.2 k (m+2)).ne eq)

theorem comparison (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    (∃! p, separator k m r p) ∧
    ∀ p, separator k m r p →
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain k m p r ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
      (let z := gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) := by
  obtain ⟨p,hp,e,h⟩ := original k m
  have a := separator_iff.mpr ⟨hp,e⟩
  refine ⟨⟨p,a,fun _ b => unique b a⟩,?_⟩
  intro q b
  rw [unique b a]
  exact h

theorem comparison_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    (∃! p, separator k m r p) ∧
    ∀ p, separator k m r p →
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * gain k m p r ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
      (let z := gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) := by
  obtain ⟨p,hp,e,h⟩ := seeded ν k m
  have a := separator_iff.mpr ⟨hp,e⟩
  refine ⟨⟨p,a,fun _ b => unique b a⟩,?_⟩
  intro q b
  rw [unique b a]
  exact h

end
end Prophet58.Geom
