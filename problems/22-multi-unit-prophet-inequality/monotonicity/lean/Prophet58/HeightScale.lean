import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Convenient sufficient heights without a binomial coefficient.
The specialization to two slots is quadratic at every horizon. -/
namespace Prophet58.Height
noncomputable section
open Real

variable {B a C : ℝ} {k n t : ℕ}

theorem binomial_bound (hn : 0 < n) (hb : 1 ≤ B) (hc : 0 < C)
    (size : C * (n:ℝ)^(k+2) ≤ a * (k+1).factorial * B^k) :
    (n.choose (k+1):ℝ) / (n * B^k) ≤ a / (C * (n:ℝ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have u := zero_lt_one.trans_le hb
  have f : 0 < ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine (div_le_div_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) (k+1) n)
    (by positivity : 0 ≤ (n:ℝ) * B^k)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,div_le_iff₀ f]
  convert mul_le_mul_of_nonneg_left size hp.le using 1 <;> ring

theorem root_lower (ht : k ≤ t) (ha : 0 ≤ a) (u : a^2 ≤ k) :
    a/((t:ℝ)+1) ≤ √(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) := by
  have v : (k:ℝ) ≤ t := by exact_mod_cast ht
  have p : 0 < (t:ℝ)+1-k := by linarith
  apply (le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow,pow_two ((t:ℝ)+1)]
  exact div_le_div₀ (by positivity) u (by positivity)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

theorem scale_lower (hk : 1 ≤ k) (ht : k ≤ t) (ha : 0 ≤ a) (u : a^2 ≤ k)
    (hc : 0 < C) :
    a/(C*((t:ℝ)+1)^2) ≤ 1/(C*t)*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) := by
  have tpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from hk.trans ht)
  calc
    _ = 1/(C*((t:ℝ)+1)) * (a/((t:ℝ)+1)) := by
      rw [div_mul_div_comm,one_mul,pow_two,mul_assoc]
    _ ≤ _ := mul_le_mul
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le))
      (root_lower ht ha u) (by positivity) (by positivity)

theorem quadratic (ht : 2 ≤ t) :
    ((t+1).choose (2+1):ℝ) / (↑(t+1:ℕ) * (7*((t:ℝ)+1)^2)^2) ≤
      1/(400*t:ℝ)*√(2/(((t:ℝ)+1)*((t:ℝ)+1-2))) := by
  have hb : (1:ℝ) ≤ 7*((t:ℝ)+1)^2 := by
    nlinarith [(show 0 ≤ (t:ℝ) by positivity)]
  have a := scale_lower (k:=2) (a:=(7/5:ℝ)) (by decide) ht
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 400)
  rw [Nat.cast_ofNat] at a
  refine le_trans ?_ a
  have x : (400:ℝ) * (↑(t+1:ℕ):ℝ)^(2+2) ≤
      (7/5:ℝ) * (↑(2+1).factorial:ℝ) * (7*((t:ℝ)+1)^2)^2 := by
    norm_num [Nat.factorial]
    nlinarith [pow_nonneg (show 0 ≤ (t:ℝ)+1 by positivity) 4]
  have v := binomial_bound (k:=2) (Nat.succ_pos t) hb (by norm_num : (0:ℝ) < 400) x
  rw [Nat.cast_succ] at v ⊢
  exact v

end
end Prophet58.Height
