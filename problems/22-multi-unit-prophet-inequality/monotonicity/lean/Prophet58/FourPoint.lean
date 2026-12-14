import Prophet58.ThreeLower

/-! An ordinary four-point law for the upper bounds. -/

namespace Prophet58.Three
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal

def tiny : ℝ := 1/10^21
def middle : ℝ := z/(1-p+z)
def peak : ℝ := 1+(1-middle)/tiny

theorem weights : 0 < tiny ∧ tiny < z ∧ z < p ∧ p < 1 := by norm_num [tiny,z,p]
theorem support_order : 0 < middle ∧ middle < 1 ∧ 1 < peak := by
  norm_num [middle,peak,p,z,tiny]

def μ : Measure ℝ :=
  ENNReal.ofReal (1-p) • Measure.dirac 0 +
  ENNReal.ofReal (p-z) • Measure.dirac middle +
  ENNReal.ofReal (z-tiny) • Measure.dirac 1 +
  ENNReal.ofReal tiny • Measure.dirac peak

theorem mass : μ univ = 1 := by
  obtain ⟨he,hz,hp,h1⟩ := weights
  have h₂ := sub_nonneg.mpr h1.le
  have h₃ := sub_nonneg.mpr hp.le
  have h₄ := sub_nonneg.mpr hz.le
  simp only [μ,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_add h₂ h₃,
    ← ENNReal.ofReal_add (add_nonneg h₂ h₃) h₄,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h₂ h₃) h₄) he.le]
  rw [show 1-p+(p-z)+(z-tiny)+tiny=1 by ring,ENNReal.ofReal_one]

theorem nn : ∀ᵐ x ∂μ, 0 ≤ x := by
  unfold μ
  simp only [ae_add_measure_iff]
  obtain ⟨a,_,b⟩ := support_order
  have e := zero_lt_one.trans b
  refine ⟨⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,
      Measure.ae_smul_measure ?_ _⟩, Measure.ae_smul_measure ?_ _⟩ <;>
      simp [a.le,e.le]

theorem eval (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = (1-p)*f 0+(p-z)*f middle+(z-tiny)*f 1+tiny*f peak := by
  have a := Ternary.atom_int f 0 (1-p)
  have b := Ternary.atom_int f middle (p-z)
  have c := Ternary.atom_int f 1 (z-tiny)
  have d := Ternary.atom_int f peak tiny
  obtain ⟨he,hz,hp,h1⟩ := weights
  unfold μ
  rw [integral_add_measure ((a.add_measure b).add_measure c) d,
    integral_add_measure (a.add_measure b) c, integral_add_measure a b]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal he.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hz.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le),smul_eq_mul]

def witness : Law where
  μ := μ
  prob := ⟨mass⟩
  nn := nn
  finite := (((Ternary.atom_int _ 0 _).add_measure
    (Ternary.atom_int _ middle _)).add_measure (Ternary.atom_int _ 1 _)).add_measure
      (Ternary.atom_int _ peak _)
  positive := by
    rw [eval]
    norm_num [middle,peak,p,z,tiny]

theorem unit_mean : mean witness = 1 := by
  change (∫ x, x ∂μ) = 1
  rw [eval]
  norm_num [middle,peak,p,z,tiny]

theorem bellman (n k : ℕ) :
    online witness (n+1) (k+1) =
    let A := online witness n k
    let B := online witness n (k+1)
    (1-p)*max A B+(p-z)*max (middle+A) B+(z-tiny)*max (1+A) B+
      tiny*max (peak+A) B := by
  rw [online]
  simpa only [zero_add] using eval
    (fun x => max (x+online witness n k) (online witness n (k+1)))

theorem witness_freq {t : ℝ} (ht : 0 < t) :
    freq witness t =
      if t < middle then p else if t < 1 then z else if t < peak then tiny else 0 := by
  change (μ {x | t < x}).toReal = _
  obtain ⟨he,hz,hp,_⟩ := weights
  obtain ⟨_,h1,h2⟩ := support_order
  have a := not_lt.mpr ht.le
  by_cases b : t < middle
  · have c := b.trans h1
    have d := c.trans h2
    simp [μ,Measure.dirac_apply,indicator,a,b,c,d,← ENNReal.ofReal_add
      (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hz.le), ← ENNReal.ofReal_add
      (sub_nonneg.mpr (hz.trans hp).le) he.le,
      ENNReal.toReal_ofReal (he.trans (hz.trans hp)).le]
  by_cases c : t < 1
  · have d := c.trans h2
    simp [μ,Measure.dirac_apply,indicator,a,b,c,d,← ENNReal.ofReal_add
      (sub_nonneg.mpr hz.le) he.le,ENNReal.toReal_ofReal (he.trans hz).le]
  by_cases d : t < peak <;>
    simp [μ,Measure.dirac_apply,indicator,a,b,c,d,ENNReal.toReal_ofReal he.le]

end
end Prophet58.Three
