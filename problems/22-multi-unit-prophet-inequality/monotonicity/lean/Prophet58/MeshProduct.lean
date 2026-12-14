import Prophet58.MeshPath
import Prophet58.OneWeights
import Mathlib.Data.Complex.ExponentialBounds

/-! Control of the product of successive derivatives using logarithms. -/

namespace Prophet58.Mesh
noncomputable section
open Real Set

def capital (b r : ℝ) := r*(log (r*b)-1)

theorem capital_step {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) :
    capital b r-capital b (r-1) ≤ log (r*b) := by
  unfold capital
  rcases hr.eq_or_lt with e|e
  · rw [← e,sub_self,zero_mul,sub_zero,one_mul]
    linarith
  have h := One.tangent (mul_pos (zero_lt_one.trans e) hb) (mul_pos (sub_pos.mpr e) hb)
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

variable {n i : ℕ} {t x b P : ℝ}

theorem cast_two (h : 2 ≤ n) : (2:ℝ) ≤ n := by exact_mod_cast h

theorem width_prod (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) :
    ((n:ℝ)-1)*(width n t/(1-width n t)) ≤ 1 := by
  have hp : (0:ℝ) < n := by linarith only [cast_two h]
  have ub := (le_div_iff₀ hp).mp (width_bounds h ht).2.2
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr (width_lt h ht))]
  linarith only [ub]

theorem factor (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (hi : i < n)
    (hb : 0 < b) (hl : ((n:ℝ)-i)*b ≤ x) (hu : x ≤ 1) :
    capital b (n-i:ℝ)-capital b ((n:ℝ)-(i+1)) ≤
      ((n:ℝ)-1)*log (x^(width n t/(1-width n t))) := by
  have h1 : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have hr : 1 ≤ (n:ℝ)-i := by linarith only [h1]
  have z := mul_pos (zero_lt_one.trans_le hr) hb
  have hx := z.trans_le hl
  have a := capital_step hb hr
  rw [show (n:ℝ)-(i+1)=n-i-1 by ring,log_rpow hx]
  have p := mul_le_mul_of_nonpos_right (width_prod h ht) (log_nonpos hx.le hu)
  linarith only [a,p,log_le_log z hl]

def viable (b P : ℝ) (n i : ℕ) :=
  0 < P ∧ P ≤ 1 ∧ capital b (n-1:ℝ)-capital b (n-i:ℝ) ≤ ((n:ℝ)-1)*log P

theorem viable_start (b : ℝ) (n : ℕ) : viable b 1 n 1 := by simp [viable]

theorem viable_step (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (hi : i < n)
    (hb : 0 < b) (hl : ((n:ℝ)-i)*b ≤ x) (hu : x ≤ 1) (hp : viable b P n i) :
    viable b (P*x^(width n t/(1-width n t))) n (i+1) := by
  have r : (i:ℝ) < n := by exact_mod_cast hi
  have hx := (mul_pos (sub_pos.mpr r) hb).trans_le hl
  have z := rpow_pos_of_pos hx (width n t/(1-width n t))
  have d := rpow_le_one hx.le hu
    (div_pos (width_pos h ht) (sub_pos.mpr (width_lt h ht))).le
  refine ⟨mul_pos hp.1 z,(mul_le_of_le_one_right hp.1.le d).trans hp.2.1,?_⟩
  rw [log_mul hp.1.ne' z.ne',Nat.cast_succ]
  linarith only [hp.2.2,factor h ht hi hb hl hu]

theorem viable_end (h : 2 ≤ n) (hb : 0 < b) (hp : viable b P n n) :
    ((n:ℝ)-1)*b/exp 1 ≤ P := by
  have h1 : 0 < (n:ℝ)-1 := by linarith only [cast_two h]
  have left := mul_pos h1 hb
  rw [← log_le_log_iff (div_pos left (exp_pos _)) hp.1,log_div left.ne' (exp_pos _).ne',
    log_exp]
  apply le_of_mul_le_mul_left _ h1
  have g := hp.2.2
  rwa [sub_self,capital,capital,zero_mul,sub_zero] at g

theorem width_square (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) :
    1/((n:ℝ)*(n+1:ℝ)) ≤ width n t^2/(1-width n t) := by
  have hn : 0 < (n:ℝ) := by linarith only [cast_two h]
  have hw := width_pos h ht
  have l := (width_bounds h ht).2.1
  rw [size,Nat.cast_succ] at l
  have g := (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mp l
  rw [div_le_div_iff₀ (by positivity) (sub_pos.mpr (width_lt h ht))]
  linarith only [g,mul_le_mul_of_nonneg_right g (mul_pos hn hw).le]

end
end Prophet58.Mesh
