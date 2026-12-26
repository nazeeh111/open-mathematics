import Prophet58.SkewVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A pair of integrals in the unit-interval parametrization of the
feedback. The sum is known exactly from the squared-jump primitive. -/
namespace Prophet58.Skew
noncomputable section
open Set MeasureTheory Bulk

def field (m : ℕ) (c s t : ℝ) := ((m:ℝ)+1)*t^m*mass c s (jump m t)
def integral (m : ℕ) (c s t : ℝ) := ∫ u in (0:ℝ)..t, field m c s u

theorem field_cont (m : ℕ) (c s : ℝ) : Continuous (field m c s) := by
  unfold field mass signed jump passMass takeMass
  fun_prop

theorem total (m : ℕ) (c : ℝ) :
    integral m c 1 1 + integral m c (-1) 1 = 2*area m 1 := by
  have a : IntervalIntegrable (field m c 1) volume (0:ℝ) 1 :=
    (field_cont m _ _).intervalIntegrable _ _
  have b : IntervalIntegrable (field m c (-1)) volume (0:ℝ) 1 :=
    (field_cont m _ _).intervalIntegrable _ _
  have d (t : ℝ) : HasDerivAt (fun u => 2*area m u)
      (field m c 1 t+field m c (-1) t) t := by
    convert (area_deriv m t).const_mul 2 using 1
    unfold field mass
    ring
  rw [integral,integral,← intervalIntegral.integral_add a b,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => 2*area m u)
      (fun t _ => d t) (a.add b),area_zero,mul_zero,sub_zero]

variable {c s u v w : ℝ}

theorem integral_nn (m : ℕ) (hc : 0 < c) (hu : c ≤ 1)
    (hs : s=1 ∨ s= -1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ integral m c s v := by
  apply intervalIntegral.integral_nonneg hv.1
  intro t ht
  have p := ht.1
  exact mul_nonneg (by positivity) (mass_pos hc hu hs (jump_range m ⟨p,ht.2.trans hv.2⟩))

theorem integral_min (m : ℕ) (u v c s a : ℝ) (h : u ≤ v) (h0 : 0 ≤ u)
    (h1 : ∀ t ∈ Icc u v, a ≤ mass c s (jump m t)) :
    (v^(m+1)-u^(m+1))*a ≤ integral m c s v-integral m c s u := by
  let f := fun t : ℝ => ((m:ℝ)+1)*t^m*a
  have d (t : ℝ) : HasDerivAt (fun u => u^(m+1)*a) (f t) t := by
    convert (hasDerivAt_pow (m+1) t).mul_const a using 1
    simp [f]
  have t₀ : IntervalIntegrable f volume u v :=
    (show Continuous f by unfold f;fun_prop).intervalIntegrable _ _
  have t₁ : IntervalIntegrable (field m c s) volume (0:ℝ) u :=
    (field_cont m _ _).intervalIntegrable _ _
  have t₂ : IntervalIntegrable (field m c s) volume u v :=
    (field_cont m _ _).intervalIntegrable _ _
  have q := intervalIntegral.integral_mono_on h t₀ t₂ (by
    intro t ht
    have z := h0.trans ht.1
    exact mul_le_mul_of_nonneg_left (h1 t ht) (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => u^(m+1)*a)
    (fun t _ => d t) t₀] at q
  rw [integral,integral,← intervalIntegral.integral_add_adjacent_intervals t₁ t₂]
  linarith only [q]

def slack (m : ℕ) (c s t : ℝ) :=
  integral m c s t+(2-ruler c s (jump m t))/((m:ℝ)+2)

theorem slack_nn (m : ℕ) (hc : 0 < c) (hu : c ≤ 1)
    (hs : s=1 ∨ s= -1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ slack m c s v := by
  have a := jump_range m hv
  have d := (abs_nonneg _).trans (variation hc.le hu hs a.1 a.2 le_rfl)
  rw [show ruler c s 1=2 by unfold ruler;ring] at d
  exact add_nonneg (integral_nn m hc hu hs hv) (div_nonneg d (by positivity))

theorem local_slack (m : ℕ) (hc : 0 < c) (hc' : c ≤ 1)
    (hs : s=1 ∨ s= -1) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (a : u ≤ w) (b : w ≤ v)
    (l : v^(m+1)-u^(m+1) ≤ 1/((m:ℝ)+2)) :
    (v^(m+1)-u^(m+1))*mass c s (jump m w) + slack m c s u ≤ slack m c s v := by
  have d := jump_anti m
  have p := jump_range m hu
  have q := jump_range m hv
  have h := a.trans b
  let r := ruler c s (jump m u)-ruler c s (jump m v)
  have z : 0 ≤ r :=
    (abs_nonneg _).trans (variation hc.le hc' hs q.1 (d hu hv h) p.2)
  have i := integral_min m u v c s (mass c s (jump m w)-r) h hu.1 (by
    intro t ht
    have t₁ : t ∈ Icc (0:ℝ) 1 := ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
    exact span hc.le hc' hs (jump_range m t₁) (jump_range m hw) q.1 p.2
      (d t₁ hv ht.2) (d hu t₁ ht.1) (d hw hv b) (d hu hw a))
  have j := mul_le_mul_of_nonneg_left l z
  unfold r at i j
  unfold slack
  simp only [div_eq_mul_inv] at j ⊢
  linarith only [i,j]

end
end Prophet58.Skew
