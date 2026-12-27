import Ticket.Ratio
import Prophet58.HeightExplicit

/-! Explicit sample lengths in the previously verified ranges. -/
namespace Prophet58.Ticket
noncomputable section
open IID Real Threshold Height
set_option maxHeartbeats 1400000
variable {k t l : ℕ}

theorem quadratic_size {C A : ℝ} (hk : 2 ≤ k) (ht : k ≤ t)
    (hC : 0 < C) (hA : 0 < A) (budget : 5*C ≤ 14*A^2)
    (size : A*((t:ℝ)+1)^2 ≤ l)
    (step : 1/(C*t)*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
        ratioInf k t-ratioInf k (t+1)) : beats k t l := by
  have hp : (0:ℝ) < (t:ℝ)+1 := by positivity
  have hz : (0:ℝ) < l := lt_of_lt_of_le (by positivity) size
  have hu : (7/5:ℝ)^2 ≤ k :=
    le_trans (by norm_num : (7/5:ℝ)^2 ≤ 2) (by exact_mod_cast hk)
  have h := (scale_lower (by omega : 1 ≤ k) ht (by norm_num) hu hC).trans_lt step
  apply multi_test hk ht (by exact_mod_cast hz)
  apply lt_of_le_of_lt _ h
  calc
    _ ≤ ((t:ℝ)+1)^2/2*(1/(A*((t:ℝ)+1)^2))^2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) size) _)
        (by positivity)
    _ ≤ _ := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_right budget (pow_nonneg hp.le 4) using 1 <;> ring

theorem multi_small (hk : 2 ≤ k) (ht : k ≤ t) (hl : 12*(t+1)^2 ≤ l)
    (h : k ≤ 4 ∨ t+1-k ≤ 17) : beats k t l := by
  refine quadratic_size (C:=400) (A:=12) hk ht (by norm_num) (by norm_num)
    (by norm_num) (by exact_mod_cast hl) ?_
  rcases h with a|a
  · exact outer_gap (by omega) ht (Or.inl a)
  exact through_seventeen (by omega) ht a

theorem two (ht : 2 ≤ t) (hl : 12*(t+1)^2 ≤ l) : beats 2 t l :=
  multi_small (by decide) ht hl (Or.inl (by decide))

theorem multi_long (hk : 2 ≤ k) (ht : k ≤ t) (hl : 60*(t+1)^2 ≤ l)
    (range : 24245 ≤ t+1 ∨ 23603 ≤ t+1-k) : beats k t l :=
  quadratic_size (C:=10000) (A:=60) hk ht (by norm_num) (by norm_num)
    (by norm_num) (by exact_mod_cast hl) (skew_long (by omega) ht range)

theorem one (ht : 1 ≤ t) (hl : 400*(t+1)^3 ≤ l) : beats 1 t l := by
  have hp : (0:ℝ) < (t:ℝ)+1 := by positivity
  have size : (400:ℝ)*((t:ℝ)+1)^3 ≤ l := by exact_mod_cast hl
  have u : (t+1) ≤ l := by
    refine le_trans ?_ hl
    have z : t+1 ≤ (t+1)^3 := by
      simpa using Nat.pow_le_pow_right (show 0 < t+1 by omega) (show 1 ≤ 3 by decide)
    omega
  have p := outer_gap (k:=1) (by decide) ht (Or.inl (by decide))
  have h := scale_lower (a:=1) (by decide : 1 ≤ 1) ht (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<400)
  apply first_test ht u
  apply lt_of_le_of_lt _ (h.trans_lt p)
  refine (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) size) hp.le).trans_eq ?_
  field_simp
  ring

end
end Prophet58.Ticket
