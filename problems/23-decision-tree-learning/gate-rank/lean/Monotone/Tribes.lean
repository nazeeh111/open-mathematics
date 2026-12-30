import Monotone.Deletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Losses in the full-list split rule for disjoint conjunctions. The
proof separates the algebra from the count of live directions. -/
namespace CubeTree.Tribes

theorem retain (a : ℚ) (hi : a ≤ 1) (q : ℕ) :
    1 - (q:ℚ)*a ≤ (1-a)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have nn : (0:ℚ) ≤ q := by exact_mod_cast Nat.zero_le _
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg nn (sq_nonneg a)]

theorem reciprocal (a : ℚ) (hi : a ≤ 1) (q : ℕ) :
    (1-a)^q*(1+q*a) ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have nn : (0:ℚ) ≤ q := by exact_mod_cast Nat.zero_le _
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr hi) q)) ih
    nlinarith [sq_nonneg a, mul_nonneg nn (sq_nonneg a)]

theorem slack (U N : ℚ) (L : ℕ) (lu : 1 ≤ U) (ll : 0 < L)
    (room : U + L < N) : (1-1/U)^L < 1-(L:ℚ)/N := by
  have lp : (0:ℚ) < L := by exact_mod_cast ll
  have u : 0 < U := by linarith
  have n : 0 < N := by linarith
  have inv : 1/U ≤ 1 := (div_le_iff₀ u).mpr (by linarith)
  have nn : 0 < 1/U := one_div_pos.mpr u
  have up : 0 < 1+(L:ℚ)*(1/U) := add_pos (by norm_num) (mul_pos lp nn)
  apply lt_of_mul_lt_mul_right _ up.le
  refine lt_of_le_of_lt (reciprocal (1/U) inv L) ?_
  field_simp
  rw [lt_div_iff₀ (mul_pos n u)]
  nlinarith [mul_lt_mul_of_pos_left room lp]

theorem fresh (w N : ℚ) (L : ℕ) (hw : 2 ≤ w) (ll : 0 < L)
    (room : w^2 + L < N) :
    (1-1/(w-1))^L < (1-1/w)^L * (1-(L:ℚ)/N) := by
  have one : 1 ≤ (w-1)^2 := by nlinarith
  have h := slack ((w-1)^2) N L one ll (by nlinarith)
  have wpos : 0 < w := by linarith
  have zpos : 0 < w-1 := by linarith
  have b : 0 < 1-1/w := sub_pos.mpr ((div_lt_iff₀ wpos).mpr (by linarith))
  have eq : 1-1/(w-1) = (1-1/w)*(1-1/(w-1)^2) := by
    field_simp
    ring
  rw [eq, mul_pow]
  exact mul_lt_mul_of_pos_left h (pow_pos b _)

theorem fresh_zero (w N : ℚ) (L : ℕ) (hw : 2 ≤ w) (ll : 0 < L)
    (room : w^2 + L < N) :
    (1-1/w)^L < (1-w/(N-L+1))^L := by
  have wpos : 0 < w := by linarith
  have hpos : 0 < N-(L:ℚ)+1 := by nlinarith [sq_nonneg w]
  apply pow_lt_pow_left₀ _ _ ll.ne'
  · exact sub_lt_sub_left ((div_lt_div_iff₀ hpos wpos).mpr (by nlinarith)) _
  exact sub_nonneg.mpr ((div_le_iff₀ wpos).mpr (by linarith))

end CubeTree.Tribes
