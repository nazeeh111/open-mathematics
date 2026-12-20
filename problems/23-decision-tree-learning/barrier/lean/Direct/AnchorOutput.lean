import Direct.AnchorFinal

/-! Budget, original-coordinate risk, and independence of unrecovered high coefficients. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- The parameter guarantee for the learned tree at a uniform random shift. -/
theorem result (K : Type) [Field K] (t : DT I) (s d n m k : ℕ)
    (e : ℚ) (pos : 0 < e) (deg : 0 < d) (budget : t.leaves ≤ s)
    (sp : 1 ≤ s)
    (first : (s:ℚ)*(2/3)^d ≤ e/4096) (second : toss n k ≤ (2/3:ℚ)^d)
    (list : s*2^(d-1)*1024 ≤ m+1) (quota : (d-1)^k*m < d^k) :
    (∀ a, within n (trained K t d n a)) ∧
    cnt (fun a => (m:ℚ)+1 ≤ ((start d (lifted K t a)).card : ℚ) ∨
        e/8 < risk t (trained K t d n a)) / trials I ≤ 1/64 := by
  refine ⟨train_depth K t d n,?_⟩
  apply (failure K t d n m k (e/8) (div_pos pos (by norm_num : (0:ℚ) < 8)) deg quota).trans
  apply le_trans _ (calibrated s d n m k e pos first second list sp)
  have lt : (t.leaves:ℚ) ≤ s := by exact_mod_cast budget
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right lt (by positivity)) (by positivity)
  apply div_le_div_of_nonneg_right _ (div_nonneg pos.le (by norm_num : (0:ℚ) ≤ 8))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lt (by norm_num : (0:ℚ) ≤ 3)) (by positivity)) le_rfl

/-- Exact agreement below the upper cutoff suffices, over any field. -/
theorem sufficient {f g : Map I K} {d : ℕ} (n : ℕ) (a : Input I)
    (h : ∀ U : Finset I, U.card < 6*d → cf f U = cf g U) :
    relabel a (plan d n (low (6*d) f) ∅ (start d f)) =
    relabel a (plan d n (low (6*d) g) ∅ (start d g)) := by
  have init : start d f = start d g := by
    ext U
    by_cases m : U.card < d
    · simp [start,m,h U (by omega)]
    simp [start,m]
  have eq : low (6*d) f = low (6*d) g := by
    funext X
    apply sum_congr rfl
    intro U _
    by_cases m : U.card < 6*d
    · simp [m,h U m]
    simp [m]
  rw [init,eq]

end Hunt

end Direct.Anchor
