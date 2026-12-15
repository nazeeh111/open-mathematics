import Prophet58.TrioFlow
import Prophet58.TrioFineTest

/-! Error budgets and conversion from scaled real bounds to the exact
rational endpoints of each reciprocal interval. -/
namespace Prophet58.Trio
noncomputable section
open Band (Tile toll epsilon total base base_pos real)

theorem budget {m : ℕ} (hu : m ≤ 211) :
    ((m:ℝ)+4)^2 * allowance (m+1) ≤ 3/1000 ∧
    ((m:ℝ)+4)^2 * (allowance (m+1)+
      (3*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+4)) ≤ 1/40 := by
  have h : (m:ℝ) ≤ 211 := by exact_mod_cast hu
  have ht : ((m:ℝ)+4)^2 ≤ 215^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw : 3*((m:ℝ)+1)+1 ≤ 645 := by linarith
  have e := mul_le_mul ht hw (by positivity) (by positivity)
  have u := mul_le_mul e (show (m:ℝ)+4 ≤ 215 by linarith)
    (by positivity) (by positivity)
  rw [allowance,Nat.cast_succ,toll,epsilon]
  constructor <;> linarith only [e,u]

theorem small_budget {m : ℕ} (hu : m ≤ 15) :
    ((m:ℝ)+4)^2 * (allowance (m+1)+
      (3*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+4)) ≤ 1/1000 := by
  have h : (m:ℝ) ≤ 15 := by exact_mod_cast hu
  have ht : ((m:ℝ)+4)^2 ≤ 20^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hw : 3*((m:ℝ)+1)+1 ≤ 60 := by linarith
  have e := mul_le_mul ht hw (by positivity) (by positivity)
  have u := mul_le_mul e (show (m:ℝ)+4 ≤ 20 by linarith)
    (by positivity) (by positivity)
  rw [allowance,Nat.cast_succ,toll,epsilon]
  linarith only [e,u]

theorem cut_budget {m : ℕ} {ts : List Tile} (h : 100*(m+4)^2*total ts ≤ 13*base) :
    ((m:ℝ)+4)^2 * (5/4*real (total ts)) ≤ 13/80 := by
  have t := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at t
  rw [real,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ base_pos (by norm_num)]
  linarith only [t,base_pos]

theorem small_cut {m : ℕ} {ts : List Tile} (h : 250*(m+4)^2*total ts ≤ base) :
    ((m:ℝ)+4)^2 * (5/4*real (total ts)) ≤ 5/1000 := by
  have t := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at t
  rw [real,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ base_pos (by norm_num)]
  linarith only [t,base_pos]

theorem den_pos (m : ℕ) : 0 < (denominatorN m:ℝ) := by
  have := base_pos
  rw [denominatorN,factor]
  push_cast
  positivity

theorem high_pos (m : ℕ) : 0 < (high m:ℝ) := by
  have := base_pos
  rw [high]
  push_cast
  positivity

theorem upper_real {m : ℕ} {y : ℝ}
    (h : ((m:ℝ)+4)^2 * (y-real (nominal m)) ≤ 3/1000) :
    y ≤ (high m:ℝ)/denominatorN m := by
  have e := mul_le_mul_of_nonneg_right h base_pos.le
  rw [real,mul_assoc,sub_mul,div_mul_cancel₀ _ base_pos.ne'] at e
  rw [le_div_iff₀ (den_pos m),high,denominatorN,factor]
  push_cast
  linarith only [e]

theorem lower_real {m : ℕ} {y : ℝ} (hu : m ≤ 211)
    (h : ((m:ℝ)+4)^2 * (real (nominal m)-y) ≤ (penalty m:ℝ)/1000) :
    (low m:ℝ)/denominatorN m ≤ y := by
  have a : penalty m*base ≤ factor m*nominal m := by
    have l := low_pos hu
    unfold low at l
    omega
  have e := mul_le_mul_of_nonneg_right h base_pos.le
  rw [real,mul_assoc,sub_mul,div_mul_cancel₀ _ base_pos.ne'] at e
  rw [div_le_iff₀ (den_pos m),low,Nat.cast_sub a,denominatorN,factor]
  push_cast
  linarith only [e]

end
end Prophet58.Trio
