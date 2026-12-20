import Direct.AnchorSuccess

/-! A finite success theorem on the original Boolean cube. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Given the exact initial low-degree coefficients, this bounds the fraction
of anchors for which the initial list is too long or the returned tree fails.
The error inside is uniform in the original variables. -/
theorem failure (K : Type) [Field K] (t : DT I) (d n m k : ℕ)
    (R : ℚ) (pos : 0 < R) (deg : 0 < d)
    (quota : (d-1)^k * m < d^k) :
    cnt (fun a => (m : ℚ)+1 ≤ ((start d (lifted K t a)).card : ℚ) ∨
       R < risk t (trained K t d n a)) / trials I ≤
      (t.leaves : ℚ) * 2^(d-1) / (m+1:ℚ) +
      (3 * (t.leaves : ℚ) * (2/3:ℚ)^d + toss n k) / R := by
  have tt : 0 < trials I := Fintype.card_pos
  have tp : 0 < (trials I : ℚ) := by exact_mod_cast tt
  let cost : Input I → ℚ := fun a => (start d (lifted K t a)).card
  have ms : (∑ a, cost a) ≤ (t.leaves : ℚ)* (trials I * 2^(d-1)) := by
    dsimp only [cost]
    exact_mod_cast begin_size K t deg
  have bound := divide_bad (fun a => risk t (trained K t d n a)) cost
    (missedBy K t d n m) R (m+1) pos (by positivity) (fun _ => Nat.cast_nonneg _) (by
      intro a h
      dsimp only [cost] at h
      have h' : (start d (lifted K t a)).card < m+1 := by exact_mod_cast h
      exact risk_count K t d n m a (Nat.le_of_lt_succ h'))
  apply bound.trans
  refine add_le_add ?_ (div_le_div_of_nonneg_right (finite_error K t d n m k quota) pos.le)
  apply (div_le_div_of_nonneg_right ms (by positivity : (0:ℚ) ≤ (m+1:ℚ)*trials I)).trans
  apply le_of_eq
  have den : (m:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- The rational budget used for the positive guarantee. -/
theorem calibrated (s d n m k : ℕ) (e : ℚ) (pos : 0 < e)
    (first : (s:ℚ) * (2/3:ℚ)^d ≤ e/4096)
    (second : toss n k ≤ (2/3:ℚ)^d)
    (list : s * 2^(d-1) * 1024 ≤ m+1) (nontrivial : 1 ≤ s) :
    (s:ℚ) * 2^(d-1) / (m+1:ℚ) +
     (3 * (s:ℚ) * (2/3:ℚ)^d + toss n k) / (e/8) ≤ 1/64 := by
  have b : (s:ℚ) * 2^(d-1) * 1024 ≤ (m:ℚ)+1 := by exact_mod_cast list
  have t : (1:ℚ) ≤ s := by exact_mod_cast nontrivial
  have f := mul_le_mul_of_nonneg_right t (show (0:ℚ) ≤ (2/3:ℚ)^d by positivity)
  have a : (s:ℚ) * 2^(d-1) / (m+1:ℚ) ≤ 1/1024 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have r : (3*(s:ℚ)*(2/3:ℚ)^d+toss n k) / (e/8) ≤ 1/128 :=
    (div_le_iff₀ (div_pos pos (by norm_num : (0:ℚ)<8))).mpr (by linarith)
  linarith

end Hunt

end Direct.Anchor
