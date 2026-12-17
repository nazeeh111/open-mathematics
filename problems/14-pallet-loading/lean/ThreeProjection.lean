import Samples

/-! Three applications of the support bound. The arithmetic assumptions
describe the stated ranges, with no assumptions about positions. -/
namespace PalletLoading.Samples

variable {W H L b n K : ℕ}

private theorem four_support (hb : b%3 ≠ 0) (h : L/b=4) (e : L%3=(2*b)%3) :
    Support L 3 b 6 (2*b+1) (2*L+2) := by
  have hp : 0<b := by omega
  have hl := (Nat.div_lt_iff_lt_mul hp).mp (show L/b < 5 by omega)
  intro u v hv
  have v4 : v ≤ 4 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b (show 5 ≤ v by omega)
    omega
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with h₀|h₀|h₀|h₀|h₀ <;> subst v <;> omega

private theorem four_support_two (hb : b%3 = 2) (h : L/b=4) (e : L%3=(2*b)%3) :
    Support L 3 b 3 (b+1) (L+2) := by
  have hp : 0<b := by omega
  have hl := (Nat.div_lt_iff_lt_mul hp).mp (show L/b < 5 by omega)
  intro u v hv
  have v4 : v ≤ 4 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b (show 5 ≤ v by omega)
    omega
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with h₀|h₀|h₀|h₀|h₀ <;> subst v <;> omega

private theorem five_support (hb : b%3 ≠ 0) (h : L/b=5) (e : L%3=0) :
    Support L 3 b 6 (2*b+1) (2*L+3) := by
  have hp : 0<b := by omega
  have hl := (Nat.div_lt_iff_lt_mul hp).mp (show L/b < 6 by omega)
  intro u v hv
  have v5 : v ≤ 5 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b (show 6 ≤ v by omega)
    omega
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
  rcases cases with h₀|h₀|h₀|h₀|h₀|h₀ <;> subst v <;> omega

private theorem three_support (hb : b%3 ≠ 0) (h : L/b=3) (e : L%3=(2*b)%3) :
    Support L 3 b 6 (2*b-1) (2*L-2) := by
  have hp : 0<b := by omega
  have hl := (Nat.div_lt_iff_lt_mul hp).mp (show L/b < 4 by omega)
  intro u v hv
  have v3 : v ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b (show 4 ≤ v by omega)
    omega
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  have bt : b%3=1 ∨ b%3=2 := by omega
  rcases cases with h₀|h₀|h₀|h₀ <;> subst v <;> rcases bt with e₁|e₂ <;> omega

/-- The exclusion behind the sharp factor five. -/
theorem four_four (pack : RealPacks W H 3 b n) (hb : b%3 ≠ 0)
    (w : W/b=4) (h : H/b=4) (wr : W%3=(2*b)%3) (hr : H%3=(2*b)%3)
    (area : W*H=n*(3*b)+K) (small : K < W%b*(H%b)) :
    3*n + 25*b + (3 + b%3) ≤ 5*(W+H) := by
  by_cases r : b%3=2
  · have z := high_bound pack (by omega) (by omega) area small
      (four_support_two r h hr) (four_support_two r w wr)
    rw [w,h] at z
    omega
  · have z := high_bound pack (by omega) (by omega) area small
      (four_support hb h hr) (four_support hb w wr)
    rw [w,h] at z
    omega

theorem five_four (pack : RealPacks W H 3 b n) (hb : b%3 ≠ 0)
    (w : W/b=5) (h : H/b=4) (wr : W%3=0) (hr : H%3=(2*b)%3)
    (area : W*H=n*(3*b)+K) (small : K < W%b*(H%b)) :
    3*n + 30*b + 3 ≤ 6*H+5*W := by
  have z := high_bound pack (by omega) (by omega) area small
    (four_support hb h hr) (five_support hb w wr)
  rw [w,h] at z
  omega

theorem three_three (pack : RealPacks W H 3 b n) (hb : b%3 ≠ 0)
    (w : W/b=3) (h : H/b=3) (wr : W%3=(2*b)%3) (hr : H%3=(2*b)%3)
    (area : W*H=n*(3*b)+K) (small : K < (b-W%b)*(b-H%b)) :
    3*n + 9*b + 3 ≤ 3*(W+H) := by
  have z := low_bound pack (by omega) (by omega) area small
    (three_support hb h hr) (three_support hb w wr)
  rw [w,h] at z
  have posH := (Nat.le_div_iff_mul_le (show 0<b by omega)).mp h.symm.le
  have posW := (Nat.le_div_iff_mul_le (show 0<b by omega)).mp w.symm.le
  omega

#print axioms four_four
#print axioms five_four
#print axioms three_three

end PalletLoading.Samples
