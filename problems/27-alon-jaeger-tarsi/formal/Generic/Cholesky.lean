import Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Positive pivots in a strictly diagonally dominant symmetric matrix of order three
-/
noncomputable section
namespace AJT.Weights.Path
open Finset

private lemma less_after (x y b n l : ℝ) (hx : |b| + |n| < x)
    (hy : |b| + |l| < y) : |l - b*n/x| < y - b*b/x := by
  have xp : 0 < x := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) hx
  apply lt_of_le_of_lt (abs_sub l _)
  rw [abs_div, abs_mul, abs_of_pos xp]
  apply lt_sub_iff_add_lt.mpr
  rw [add_assoc, ← add_div, ← abs_mul_abs_self b, ← mul_add]
  have hb : |b| * (|n| + |b|) / x ≤ |b| := by
    apply (div_le_iff₀ xp).mpr
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (add_comm _ _).le.trans hx.le
  linarith only [hb,hy]

private lemma final_pos (y z a : ℝ) (hy : |a| < y) (hz : |a| < z) :
    0 < z - a*a/y := by
  apply sub_pos.mpr
  apply (div_lt_iff₀ ((abs_nonneg _).trans_lt hy)).mpr
  rw [← abs_mul_abs_self a]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz.le (abs_nonneg _))
    (mul_lt_mul_of_pos_left hy ((abs_nonneg _).trans_lt hz))

def tri (b c d : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 1 else if i = 0 then (if j = 1 then b else c)
  else if i = 1 ∧ j = 2 then d else 0

def pivots (x y z : ℝ) (i : Fin 3) := if i=0 then x else if i=1 then y else z

theorem positive_three (H : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, H i j = H j i)
    (h0 : |H 0 1| + |H 0 2| < H 0 0)
    (h1 : |H 0 1| + |H 1 2| < H 1 1)
    (h2 : |H 0 2| + |H 1 2| < H 2 2) :
    ∃ b c d : ℝ, ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧
      ∀ i j, ∑ a, w a * tri b c d a i * tri b c d a j = H i j := by
  let x := H 0 0
  let b := H 0 1
  let c := H 0 2
  let y := H 1 1 - b*b/x
  let l := H 1 2 - b*c/x
  let z := H 2 2 - c*c/x
  have xp : 0 < x := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) h0
  have yl : |l| < y := less_after _ _ _ _ _ h0 h1
  have zl : |l| < z := by
    have h := less_after _ _ _ _ _ (lt_of_eq_of_lt (add_comm _ _) h0) h2
    rw [mul_comm (H 0 2) (H 0 1)] at h
    exact h
  have yp : 0 < y := (abs_nonneg _).trans_lt yl
  have zp := final_pos y z l yl zl
  refine ⟨b/x,c/x,l/y,pivots x y (z-l*l/y),?_,?_⟩
  · intro i
    unfold pivots
    split
    · exact xp
    split
    · exact yp
    exact zp
  have scale (u v : ℝ) : x * (u/x) * (v/x) = u*v/x := by
    rw [mul_div_cancel₀ _ xp.ne',← mul_div_assoc]
  have diag : y * (l/y) * (l/y) = l*l/y := by
    rw [mul_div_cancel₀ _ yp.ne',← mul_div_assoc]
  have lhs (i j : Fin 3) : ∑ a, pivots x y (z-l*l/y) a *
      tri (b/x) (c/x) (l/y) a i * tri (b/x) (c/x) (l/y) a j = H i j := by
    have e10 := sym 1 0
    have e20 := sym 2 0
    have e21 := sym 2 1
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,tri,pivots,scale,diag,mul_div_cancel₀ _ xp.ne',
        mul_div_cancel₀ _ yp.ne',e10,e20,e21] <;>
      simp only [x,y,z,l,b,c] <;> ring
  exact lhs

end AJT.Weights.Path
