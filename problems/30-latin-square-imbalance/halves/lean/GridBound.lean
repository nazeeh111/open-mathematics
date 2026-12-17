import Penalties
import GridPaths

/-! The two tests for excluding a path with a small sum of distances to the window. -/

namespace Balance.Blocks
open Finset
variable {n M N : ℕ}

def endpoint (a w : ℤ) := if w < 0 then a else a+2

theorem window_linear (a d w R : ℤ) (hw : |w| ≤ R) :
    w * d ≤ w * endpoint a w + R * gap a d := by
  have h := mul_le_mul_of_nonneg_right hw (nonneg a d)
  suffices w * (d - endpoint a w) ≤ |w| * gap a d by
    rw [mul_sub] at this
    linarith
  unfold endpoint
  split
  next hn =>
    rw [abs_of_neg hn, neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonpos_left _ hn.le
    unfold gap
    omega
  next hn =>
    rw [abs_of_nonneg (le_of_not_gt hn)]
    apply mul_le_mul_of_nonneg_left _ (le_of_not_gt hn)
    unfold gap
    omega

def outside (a lower upper : ℤ) := max 0 (max (lower - a - 2) (a - upper))

theorem discard (a K : ℤ) (lower upper d : Fin n → ℤ)
    (lo : ∀ s, lower s ≤ d s) (hi : ∀ s, d s ≤ upper s)
    (test : K < ∑ s, outside a (lower s) (upper s)) :
    K < ∑ s, gap a (d s) := by
  refine lt_of_lt_of_le test (sum_le_sum fun s _ => ?_)
  have hl := lo s
  have hu := hi s
  unfold outside gap
  omega

/-- Strict separation proves the gap inequality for every path to the endpoint. -/
theorem separate (C : Fin n → Grid) (w : Fin n → ℤ) (V : Grid)
    (a R K : ℤ) (hR : 0 ≤ R) (maxWeight : ∀ s, |w s| ≤ R)
    (pot : Potential M N (fun i j => ∑ s, w s * C s i j) V)
    (test : (∑ s, w s * endpoint a (w s)) + K * R < V M N)
    {l : Vertices} (h : Path M N l) : K < ∑ s, gap a (total (C s) l) := by
  have hv := path_bound pot h le_rfl le_rfl
  rw [weighted] at hv
  have hs := sum_le_sum (s := univ)
    (fun s _ => window_linear a (total (C s) l) (w s) R (maxWeight s))
  rw [sum_add_distrib, ← mul_sum] at hs
  by_contra! hK
  have he := mul_le_mul_of_nonneg_left hK hR
  linarith

/-- The energy window used in the first test, once the mean is known. -/
theorem energy (W : ℤ) (d : Fin 44 → ℤ)
    (mean : ∑ s, d s = 113564 + W) (small : ∑ s, gap 2610 (d s) ≤ 116) :
    1160 ≤ W ∧ W ≤ 1480 := by
  have h1 : ∑ s, ((2610 : ℤ) - d s) ≤ ∑ s, gap 2610 (d s) := by
    apply sum_le_sum
    intro i _
    unfold gap
    omega
  have h2 : ∑ s, (d s - 2612) ≤ ∑ s, gap 2610 (d s) := by
    apply sum_le_sum
    intro i _
    unfold gap
    omega
  simp only [sum_sub_distrib, mean, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1 h2
  omega

end Balance.Blocks
