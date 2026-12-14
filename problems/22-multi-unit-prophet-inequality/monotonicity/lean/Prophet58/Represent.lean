import Prophet58.Balance
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
Recover ordinary label distributions from the positive functionals.
Only the restriction of each test to [0,1] matters.
-/

namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory
open scoped ENNReal CompactlySupported

def extendTest : C_c(↑unit,ℝ) →ₗ[ℝ] Test where
  toFun f := ⟨fun x => f (projIcc 0 1 zero_le_one x), f.continuous.comp continuous_projIcc⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def restrictTest (g : Test) : C_c(↑unit,ℝ) where
  toFun := fun x => g x
  continuous_toFun := g.continuous.comp continuous_subtype_val
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

variable {F : Probe} {q : ℝ}

theorem Positive.mono (h : Positive F) {f g : Test} (he : ∀ x ∈ unit, f x ≤ g x) :
    F f ≤ F g := by
  have H := h (g - f) (fun x hx => sub_nonneg.mpr (he x hx))
  rwa [map_sub,sub_nonneg] at H

theorem Positive.congr (h : Positive F) (f g : Test) (he : ∀ x ∈ unit, f x = g x) :
    F f = F g := le_antisymm (h.mono (fun x hx => (he x hx).le))
      (h.mono (fun x hx => (he x hx).ge))

theorem Positive.null (h : Positive F) (hz : F 1 = 0) (f : Test) : F f = 0 := by
  have u (g : Test) : F g ≤ 0 := by
    obtain ⟨q,_,hq⟩ := attain g.continuous
    have e := h.mono (f := g) (g := g q • (1:Test)) (by
      intro x hx
      change g x ≤ g q * 1
      rw [mul_one]
      exact hq x hx)
    rwa [map_smul,hz,smul_zero] at e
  have v := u (-f)
  rw [map_neg,neg_nonpos] at v
  exact le_antisymm (u f) v

theorem Positive.represent (h : Positive F) (w : 0 < F 1) :
    ∃ P : Label, ∀ g : Test, F g = F 1 * P.avg g := by
  let Λ := F.comp extendTest
  have hv : ∀ f, 0 ≤ f → 0 ≤ Λ f := by
    intro f hf
    exact h _ (fun x _ => hf (projIcc 0 1 zero_le_one x))
  let ν := RealRMK.rieszMeasure hv
  let μ := ν.map (fun z : ↑unit => z.val)
  have ev (g : Test) : (∫ x, g x ∂μ) = F g := by
    have ms : Measurable (fun z : ↑unit => z.val) := measurable_subtype_coe
    unfold μ
    rw [integral_map ms.aemeasurable g.continuous.aestronglyMeasurable]
    change (∫ x, restrictTest g x ∂ν) = F g
    refine (RealRMK.integral_rieszMeasure hv (restrictTest g)).trans ?_
    apply h.congr
    intro x hx
    change g ↑(projIcc 0 1 zero_le_one x) = g x
    rw [projIcc_of_mem _ hx]
  have mass : (μ univ).toReal = F 1 := by
    have e := ev 1
    change (∫ _ : ℝ, (1:ℝ) ∂μ) = _ at e
    simpa [integral_const,Measure.real] using e
  have e : 0 < (μ univ).toReal := mass.symm ▸ w
  obtain ⟨h1,h2⟩ := ENNReal.toReal_pos_iff.mp e
  let P : Label := {
    μ := (μ univ)⁻¹ • μ
    prob := ⟨by
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h1.ne' h2.ne]⟩
    support := by
      apply Measure.ae_smul_measure
      exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun x => x.property) }
  refine ⟨P,?_⟩
  intro g
  change F g = F 1 * (∫ x, g x ∂(μ univ)⁻¹ • μ)
  rw [integral_smul_measure,ENNReal.toReal_inv,mass,ev,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ w.ne',one_mul]

def point (hq : q ∈ unit) : Label where
  μ := Measure.dirac q
  prob := inferInstance
  support := by simp [hq.1,hq.2]

theorem point_rate (hq : q ∈ unit) : (point hq).rate = q := by
  simp [point,Label.rate,Label.avg]

theorem Positive.as_label (h : Positive F) (hq : q ∈ unit) :
    ∃ P : Label, (F 1 = 0 → P = point hq) ∧ ∀ g : Test, F g = F 1 * P.avg g := by
  rcases lt_or_eq_of_le (h 1 (fun _ _ => zero_le_one)) with hw|hw
  · obtain ⟨P,hP⟩ := h.represent hw
    exact ⟨P,fun u => (hw.ne' u).elim,hP⟩
  exact ⟨point hq,fun _ => rfl, fun g => by rw [h.null hw.symm g,← hw,zero_mul]⟩

end
end Prophet58.Threshold
