import Monotone.Transcript

/-! A numerical certificate for preliminary scans, the fee carried by
nested calls, and replay after a failed test of the enabling subcube. -/
namespace CubeTree.GuardFee
open Finset

/-- Every surviving nontrivial term contains a surviving nonsingleton
or a new singleton. Each such witness can occur in at most D rows. -/
theorem covers {I J : Type} [DecidableEq I] [DecidableEq J]
    (rows : Finset I) (kept born : Finset J) (uses : J → Finset I)
    (D : ℕ) (live : ∀ x ∈ rows, ∃ j ∈ kept ∪ born, x ∈ uses j)
    (cap : ∀ j ∈ kept ∪ born, (uses j).card ≤ D) :
    rows.card ≤ D*(kept.card+born.card) := by
  calc
    _ ≤ ((kept ∪ born).biUnion uses).card :=
      card_le_card fun x hx => mem_biUnion.mpr (live x hx)
    _ ≤ ∑ j ∈ kept ∪ born, (uses j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ kept ∪ born, D := sum_le_sum cap
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      exact Nat.mul_le_mul_left D (card_union_le _ _)

/-- Pay all preliminary errors at the start of a scan, including the
last unfinished scan. The inequalities are written without division. -/
theorem votes {D m r t a : ℚ} (one : 1 ≤ D)
    (probes : 0 ≤ t)
    (start : m ≤ r+2*D^2*t)
    (retire : 128*D^3*a ≤ 2*D*(m+D*t)) :
    16*D^2*(4*a-t) ≤ r-13*D^2*t := by
  have dp : 0 < D := by linarith
  have cross : D*t ≤ D^2*t := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) probes
  apply le_of_mul_le_mul_left _ dp
  linarith [mul_le_mul_of_nonneg_left start dp.le, mul_le_mul_of_nonneg_left cross dp.le]

def target (s r tag : ℚ) := 16*s*(r-1)-6*s+s*tag

theorem scale {s s' r tag : ℚ} (up : s ≤ s') (big : 2 ≤ r)
    (nn : 0 ≤ tag) : target s r tag ≤ target s' r tag := by
  unfold target
  linarith [mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ 16*(r-1)-6+tag by linarith)]

theorem low {s t r b : ℚ} (large : 8*t ≤ s) (t1 : 1 ≤ t)
    (r2 : 2 ≤ r) (paid : b ≤ t*r) :
    b+4 ≤ target s r 0 := by
  unfold target
  linarith [mul_nonneg (show 0 ≤ 16*s-t by linarith) (sub_nonneg.mpr r2)]

/-- All but the single equal-rank child. k counts calls and q the
difference between parent rank and their total rank-minus-one weight. -/
theorem many {s t w q k a b : ℚ} (scaleBound : 8*t ≤ s)
    (t1 : 1 ≤ t) (room : 1 ≤ q) (someCall : 1 ≤ k)
    (extra : 2 ≤ q ∨ 2 ≤ k)
    (children : a ≤ 16*s*w-4*s*k) (paid : b ≤ t*(q+k)) :
    a+b+4 ≤ target s (w+q) 0 := by
  unfold target
  have x : 0 ≤ 16*s-t := by linarith
  have y : 0 ≤ 4*s-t := by linarith
  rcases extra with q2|k2
  · linarith [mul_nonneg x (sub_nonneg.mpr q2),mul_nonneg y (sub_nonneg.mpr someCall)]
  linarith [mul_nonneg x (sub_nonneg.mpr room),mul_nonneg y (sub_nonneg.mpr k2)]

theorem tag {s r tagA tagB a b : ℚ} (pos : 0 ≤ s)
    (gain : tagA+1 ≤ tagB) (child : a ≤ target s r tagA)
    (paid : b ≤ s) :
    a+b ≤ target s r tagB := by
  unfold target at *
  linarith [mul_le_mul_of_nonneg_left gain pos]

/-- Distinct pins can be replayed without losing the raw-probe credit. -/
theorem replay {initial old drop mistakes new errors K : ℕ}
    (few : drop ≤ initial)
    (size : new+drop = old+initial)
    (once : errors ≤ mistakes+1)
    (bound : 4*mistakes ≤ K+old) :
    4*errors ≤ K+4+new := by omega

/-- A full ordinary subtree at that many levels has enough room for
all occurrences of a cutoff partition. -/
theorem copies {n d count : ℕ} (small : d ≤ n)
    (volume : count * 2^(n-d) ≤ 2^n) :
    count ≤ 2^d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2^(n-d))
  rw [← pow_add, Nat.add_sub_of_le small]
  exact volume

end CubeTree.GuardFee
