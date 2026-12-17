import Prophet58.EnvelopeLaw

/-! Three-point output laws. The atom probabilities and reward heights
may vary independently. No limiting or escaped mass occurs here. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Set MeasureTheory Real Threshold
open scoped ENNReal

structure Output where
  u : ℝ
  t : ℝ
  A : ℝ
  h : ℝ
  lt_one : u < 1
  tin : t ∈ Ioo (0:ℝ) u
  pos : 0 < A
  rise : 0 < h

namespace Output
variable (G : Output)

theorem up : 0 < G.u := G.tin.1.trans G.tin.2
theorem zero_pos : 0 < 1-G.u := sub_pos.mpr G.lt_one
theorem mid_pos : 0 < G.u-G.t := sub_pos.mpr G.tin.2
theorem hi_pos : 0 < G.t := G.tin.1

def μ : Measure ℝ :=
  ENNReal.ofReal (1-G.u) • Measure.dirac 0 +
  ENNReal.ofReal (G.u-G.t) • Measure.dirac G.A +
  ENNReal.ofReal G.t • Measure.dirac (G.A+G.h)

theorem mass : G.μ univ = 1 := by
  simp only [μ,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_add G.zero_pos.le G.mid_pos.le,
    ← ENNReal.ofReal_add (add_nonneg G.zero_pos.le G.mid_pos.le) G.hi_pos.le]
  rw [show 1-G.u+(G.u-G.t)+G.t=1 by ring, ENNReal.ofReal_one]

theorem nn : ∀ᵐ x ∂G.μ, 0 ≤ x := by
  unfold μ
  simp only [ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
    Measure.ae_smul_measure ?_ _⟩ <;> simp [G.pos.le, (add_pos G.pos G.rise).le]

theorem moment : (∫ x, x ∂G.μ) = G.A*G.u+G.h*G.t := by
  have a := Ternary.atom_int (fun x => x) 0 (1-G.u)
  have b := Ternary.atom_int (fun x => x) G.A (G.u-G.t)
  have c := Ternary.atom_int (fun x => x) (G.A+G.h) G.t
  unfold μ
  rw [integral_add_measure (a.add_measure b) c,integral_add_measure a b]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal G.zero_pos.le,
    ENNReal.toReal_ofReal G.mid_pos.le,ENNReal.toReal_ofReal G.hi_pos.le,smul_eq_mul]
  ring

def law : Law where
  μ := G.μ
  prob := ⟨G.mass⟩
  nn := G.nn
  finite := ((Ternary.atom_int _ 0 _).add_measure
    (Ternary.atom_int _ G.A _)).add_measure (Ternary.atom_int _ (G.A+G.h) _)
  positive := by
    rw [G.moment]
    exact add_pos (mul_pos G.pos G.up) (mul_pos G.rise G.hi_pos)

theorem mean_eq : mean G.law = G.A*G.u+G.h*G.t := G.moment

theorem freq_eq {y : ℝ} (hy : 0 < y) :
    freq G.law y = if y < G.A then G.u else if y < G.A+G.h then G.t else 0 := by
  change (G.μ {x | y < x}).toReal = _
  have a := not_lt.mpr hy.le
  by_cases b : y < G.A
  · have v := b.trans (lt_add_of_pos_right G.A G.rise)
    simp [μ,Measure.dirac_apply,indicator,a,b,v,
      ← ENNReal.ofReal_add G.mid_pos.le G.hi_pos.le,ENNReal.toReal_ofReal G.up.le]
  by_cases v : y < G.A+G.h
  · simp [μ,Measure.dirac_apply,indicator,a,b,v,ENNReal.toReal_ofReal G.hi_pos.le]
  simp [μ,Measure.dirac_apply,indicator,a,b,v]

theorem areas (x y : ℝ) :
    (∫ t, (Ioo 0 G.A).indicator (fun _ => x) t +
        (Ico G.A (G.A+G.h)).indicator (fun _ => y) t ∂heights) = G.A*x+G.h*y := by
  have e : heights.restrict (Ioo 0 G.A) = volume.restrict (Ioo 0 G.A) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 G.A ⊆ Ioi 0 from fun _ h => h.1)]
  have f : heights.restrict (Ico G.A (G.A+G.h)) = volume.restrict (Ico G.A (G.A+G.h)) := by
    rw [heights,Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (show Ico G.A (G.A+G.h) ⊆ Ioi 0 from fun _ h => G.pos.trans_le h.1)]
  have i : IntegrableOn (fun _ => x) (Ioo 0 G.A) heights := by
    rw [IntegrableOn,e]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have j : IntegrableOn (fun _ => y) (Ico G.A (G.A+G.h)) heights := by
    rw [IntegrableOn,f]
    exact integrableOn_const.mpr (Or.inr (by rw [volume_Ico]; exact ENNReal.ofReal_lt_top))
  rw [integral_add (i.integrable_indicator measurableSet_Ioo)
        (j.integrable_indicator measurableSet_Ico),
      integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ico,e,f,
      setIntegral_const,setIntegral_const,volume_real_Ioo,volume_real_Ico]
  simp [smul_eq_mul,max_eq_left G.pos.le,max_eq_right G.pos.le,
    max_eq_left G.rise.le,max_eq_right G.rise.le]

theorem payoff (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∫ y, f (freq G.law y) ∂heights) = G.A*f G.u + G.h*f G.t := by
  rw [← G.areas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change 0 < t at ht
  rw [G.freq_eq ht]
  by_cases u : t < G.A
  · simp [indicator,u,ht,not_le.mpr u]
  by_cases r : t < G.A+G.h
  · simp [indicator,u,r,le_of_not_gt u]
  simp [indicator,u,r,hf]

theorem benchmark (n k : ℕ) : prophet G.law n k =
    G.A*Beta.capped G.u n k+G.h*Beta.capped G.t n k :=
  G.payoff (fun x => Beta.capped x n k) (Ternary.zero_capped n k)

theorem curve {x : ℝ} (hx : x ∈ unit) :
    integrated G.law x = G.A*min x G.u+G.h*min x G.t := by
  simp only [integrated,portion,max_eq_left hx.1]
  exact G.payoff (fun p => min x p) (min_eq_right hx.1)

end Output
end
end Prophet58.CurveTransfer
