import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Puts for the centered geometric increment q - (1-q)A.
An affine family gives the exact function, including all real strikes. -/
namespace Prophet58.Geom
noncomputable section
open Set

def chord (q z : ℝ) (n : ℕ) := q^n*(z+n*(1-q))
def put (q z : ℝ) := sSup (range (chord q z))

variable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)

theorem chord_next (q z : ℝ) (n : ℕ) :
    chord q z (n+1) = q * chord q (z+(1-q)) n := by
  unfold chord
  rw [Nat.cast_succ,pow_succ]
  ring

include hq hu

theorem right_chord {z : ℝ} (hz : q ≤ z) (n : ℕ) : chord q z n ≤ z := by
  induction n generalizing z with
  | zero => simp [chord]
  | succ n ih =>
    rw [chord_next]
    have m : 0 ≤ 1-q := sub_nonneg.mpr hu.le
    apply (mul_le_mul_of_nonneg_left (ih (hz.trans (le_add_of_nonneg_right m))) hq).trans
    linarith only [mul_le_mul_of_nonneg_right hz m]

theorem chord_bound (z : ℝ) (n : ℕ) : chord q z n ≤ max q z := by
  refine le_trans ?_ (right_chord hq hu (le_max_left q z) n)
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_right q z) le_rfl) (pow_nonneg hq n)

theorem bounded (z : ℝ) : BddAbove (range (chord q z)) := by
  refine ⟨max q z,?_⟩
  rintro _ ⟨i,rfl⟩
  exact chord_bound hq hu z i

theorem below (z : ℝ) (n : ℕ) : chord q z n ≤ put q z :=
  le_csSup (bounded hq hu z) (mem_range_self n)

theorem at_zero (z : ℝ) : z ≤ put q z := by
  simpa only [chord,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul] using below hq hu z 0

theorem put_nonneg (z : ℝ) : 0 ≤ put q z := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-z/(1-q))
  rw [div_lt_iff₀ (sub_pos.mpr hu)] at hn
  exact (mul_nonneg (pow_nonneg hq n)
    (by linarith only [hn] : 0 ≤ z+n*(1-q))).trans (below hq hu z n)

theorem put_bound (z : ℝ) : put q z ≤ max q z := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i,rfl⟩
  exact chord_bound hq hu z i

theorem put_right {z : ℝ} (hz : q ≤ z) : put q z = z :=
  le_antisymm ((put_bound hq hu z).trans (max_eq_right hz).le) (at_zero hq hu z)

omit hq hu in
theorem mul_put {z t a : ℝ} (ht : 0 < t)
    (f : ∀ n, t*chord q z n ≤ a) : t*put q z ≤ a := by
  rw [mul_comm,← le_div_iff₀ ht]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i,rfl⟩
  rw [le_div_iff₀ ht,mul_comm]
  exact f i

theorem recursion (z : ℝ) :
    (1-q)*max 0 (z-q)+q*put q (z+(1-q)) = put q z := by
  rcases le_total q z with a|a
  · rw [put_right hq hu a,put_right hq hu (a.trans (le_add_of_nonneg_right
      (sub_nonneg.mpr hu.le))),max_eq_right (sub_nonneg.mpr a)]
    ring
  rw [max_eq_left (sub_nonpos.mpr a),mul_zero,zero_add]
  apply le_antisymm
  · rcases hq.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact put_nonneg le_rfl (by norm_num) z
    apply mul_put h
    intro n
    rw [← chord_next]
    exact below hq hu z (n+1)
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    cases i with
    | zero =>
      rw [chord,Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
      have u := mul_le_mul_of_nonneg_left (at_zero hq hu (z+(1-q))) hq
      linarith only [u,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu.le)]
    | succ n =>
      rw [chord_next]
      exact mul_le_mul_of_nonneg_left (below hq hu _ n) hq

end
end Prophet58.Geom
