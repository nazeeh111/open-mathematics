import Prophet58.Payoff

/-!
The three-point laws with masses p,p,1-2p at 0,1,2. The integral
formulas in this file use the same probability measure, layer integrals,
and online values as the infimum over all laws.
-/

namespace Prophet58
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

structure Ternary where
  p : ℝ
  pos : 0 < p
  small : 2*p ≤ 1

namespace Ternary
variable (D : Ternary)

def r : ℝ := 1-2*D.p
def q : ℝ := 1-D.p

theorem r_nonneg : 0 ≤ D.r := sub_nonneg.mpr D.small

theorem p_r : D.p+D.r = D.q := by unfold q r; ring

theorem q_nonneg : 0 ≤ D.q := by
  rw [← D.p_r]
  exact add_nonneg D.pos.le D.r_nonneg

def μ : Measure ℝ :=
  ENNReal.ofReal D.p • Measure.dirac 0 + ENNReal.ofReal D.p • Measure.dirac 1 +
    ENNReal.ofReal D.r • Measure.dirac 2

theorem mass : D.μ univ = 1 := by
  simp only [μ, Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_add D.pos.le D.pos.le,
    ← ENNReal.ofReal_add (add_nonneg D.pos.le D.pos.le) D.r_nonneg]
  rw [show D.p+D.p+D.r=1 by unfold r; ring, ENNReal.ofReal_one]

theorem nn : ∀ᵐ x ∂D.μ, 0 ≤ x := by
  unfold μ
  simp only [ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,
      Measure.ae_smul_measure ?_ _⟩ <;> simp

theorem atom_int (f : ℝ → ℝ) (x w : ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
  integrable_dirac.smul_measure ENNReal.ofReal_ne_top

theorem integral (f : ℝ → ℝ) : (∫ x, f x ∂D.μ) = D.p*f 0+D.p*f 1+D.r*f 2 := by
  have a := atom_int f 0 D.p
  have b := atom_int f 1 D.p
  have c := atom_int f 2 D.r
  unfold μ
  rw [integral_add_measure (a.add_measure b) c, integral_add_measure a b]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal D.pos.le,
    ENNReal.toReal_ofReal D.r_nonneg,smul_eq_mul]

def law : Law where
  μ := D.μ
  prob := ⟨D.mass⟩
  nn := D.nn
  finite := ((atom_int _ 0 _).add_measure (atom_int _ 1 _)).add_measure (atom_int _ 2 _)
  positive := by
    rw [D.integral]
    linarith only [D.pos,D.r_nonneg]

theorem first_moment : mean D.law = D.q + D.r := by
  change (∫ x, x ∂D.μ) = _
  rw [D.integral,← D.p_r]
  ring

theorem bellman (n k : ℕ) :
    online D.law (n+1) (k+1) =
    let A := online D.law n k
    let B := online D.law n (k+1)
    D.p*max A B+D.p*max (1+A) B+D.r*max (2+A) B := by
  rw [online]
  simpa only [zero_add] using D.integral
    (fun x => max (x+online D.law n k) (online D.law n (k+1)))

theorem freq_eq {t : ℝ} (ht : 0 < t) :
    freq D.law t = if t < 1 then D.q else if t < 2 then D.r else 0 := by
  change (D.μ {x | t < x}).toReal = _
  have a := not_lt.mpr ht.le
  by_cases h : t < 1
  · have b : t < 2 := by linarith
    simp [μ,Measure.dirac_apply,indicator,a,h,b,← ENNReal.ofReal_add D.pos.le D.r_nonneg,
      ENNReal.toReal_ofReal D.q_nonneg,D.p_r]
  by_cases b : t < 2
  · simp [μ,Measure.dirac_apply,indicator,a,h,b,ENNReal.toReal_ofReal D.r_nonneg]
  simp [μ,Measure.dirac_apply,indicator,a,h,b]

theorem areas (x y : ℝ) :
    (∫ t, (Ioo (0:ℝ) 1).indicator (fun _ => x) t +
        (Ico (1:ℝ) 2).indicator (fun _ => y) t ∂heights) = x+y := by
  have e : heights.restrict (Ioo 0 1) = volume.restrict (Ioo 0 1) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
  have f : heights.restrict (Ico 1 2) = volume.restrict (Ico 1 2) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico (1:ℝ) 2 ⊆ Ioi 0 from fun _ h => lt_of_lt_of_le zero_lt_one h.1)]
  have i : IntegrableOn (fun _ => x) (Ioo 0 1) heights := by
    rw [IntegrableOn,e]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have j : IntegrableOn (fun _ => y) (Ico 1 2) heights := by
    rw [IntegrableOn,f]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ico]; exact ENNReal.ofReal_lt_top))
  rw [integral_add (i.integrable_indicator measurableSet_Ioo)
        (j.integrable_indicator measurableSet_Ico),
      integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ico,e,f,
      setIntegral_const,setIntegral_const,volume_real_Ioo,volume_real_Ico]
  norm_num

theorem zero_capped (n k : ℕ) : Beta.capped 0 n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [Beta.capped,ih]

theorem layers (n k : ℕ) : prophet D.law n k =
    Beta.capped D.q n k + Beta.capped D.r n k := by
  unfold prophet
  rw [← areas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change 0 < t at ht
  rw [D.freq_eq ht]
  by_cases h : t < 1
  · simp [indicator,h,ht,not_le.mpr h]
  by_cases u : t < 2
  · simp [indicator,h,u,le_of_not_gt h]
  simp [indicator,h,u,zero_capped]

end Ternary
end
end Prophet58
