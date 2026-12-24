import Prophet58.PolarGrid
import Prophet58.Tree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt

/-! Translation from the integer test to real slope and cost inequalities. -/

namespace Prophet58.Polar.Grid
noncomputable section
open Real

def unit (i : ℕ) : ℝ := i/(scale:ℝ)
def angle (i : ℕ) : ℝ := i/(denom:ℝ)
def cutoff : ℝ := 1/20

theorem denominator : 0 < (denom:ℝ) := by norm_num [denom]
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

private theorem real_test {M : ℕ} {t u A v B x C S T : ℝ} (hs : 0 < S) (hd : 0 < T)
    (h₁ : T*x+19*t*x ≤ T*u+19*t*v)
    (h₂ : (A+19*(B+x))*T^M+19*v*t^M ≤ 20*C*T^M+19*x*t^M) :
    cutoff*(x/S-u/S) ≤ (1-cutoff)*(t/T)*(v/S-x/S) ∧
    mix cutoff (A/S) (B/S) + (1-cutoff)*(x/S+(v/S-x/S)*(t/T)^M) ≤ C/S := by
  unfold mix cutoff
  constructor
  · calc
      _ = (T*(x-u))/(20*S*T) := by field_simp; ring
      _ ≤ (19*t*(v-x))/(20*S*T) :=
        div_le_div_of_nonneg_right (by linarith only [h₁]) (by positivity)
      _ = _ := by field_simp; ring
  · rw [div_pow]
    have hT : 0 < T^M := by positivity
    calc
      _ = ((A+19*(B+x))*T^M+19*(v-x)*t^M)/(20*S*T^M) := by field_simp; ring
      _ ≤ (20*C*T^M)/(20*S*T^M) :=
        div_le_div_of_nonneg_right (by linarith only [h₂]) (by positivity)
      _ = _ := by field_simp; ring

theorem tests (M t u A v B x C : ℕ) (h : valid M t u A v B x C = true) :
    0 ≤ angle t ∧ angle t ≤ 1 ∧ 0 ≤ unit x ∧ unit x ≤ unit v ∧
    cutoff*(unit x-unit u) ≤ (1-cutoff)*angle t*(unit v-unit x) ∧
    mix cutoff (unit A) (unit B) +
      (1-cutoff)*(unit x+(unit v-unit x)*(angle t)^M) ≤ unit C := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht,_⟩,hv⟩,h₁⟩,h₂⟩ := h
  unfold angle unit
  refine ⟨div_nonneg (Nat.cast_nonneg _) denominator.le,
    (div_le_one denominator).mpr (by exact_mod_cast ht),
    div_nonneg (Nat.cast_nonneg _) scale_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hv) scale_pos.le,?_⟩
  apply real_test scale_pos denominator
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem strict32 :
    14367/100000*Real.sqrt (cutoff*32) < unit 596982352556*31-unit 18324715236603 := by
  have a : Real.sqrt (cutoff*32) < (126492:ℝ)/100000 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 126492/100000)]
    norm_num [cutoff]
  unfold unit scale
  push_cast
  linarith only [a]

theorem strict34 :
    143724/1000000*Real.sqrt (cutoff*34) < unit 590613256901*33-unit 19302844093332 := by
  have a : Real.sqrt (cutoff*34) < (1303841:ℝ)/1000000 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1303841/1000000)]
    norm_num [cutoff]
  unfold unit scale
  push_cast
  linarith only [a]

end
end Prophet58.Polar.Grid
