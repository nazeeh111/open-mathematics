import Direct.PeakPacking
import Direct.PeakMarkers
import Direct.PeakContest
import Direct.PeakPrediction
import Direct.PeakIsolation

/-! Finite transfer of the uniform leaf lower bound. This module also collects the independent parts of the construction. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

variable {I : Type} [DecidableEq I] [Fintype I] {T : UniformBarrier.Tree I}
  {f g : Input I → Bool} {D L u : ℕ} {M : ℤ} {E : Finset (Input I)}

theorem distortion (T : UniformBarrier.Tree I) (f g : Input I → Bool) :
    gain T f - gain T g ≤ 2*((univ.filter fun x => f x ≠ g x).card : ℤ) := by
  have g' : gain T f - gain T g ≤
      ∑ x : Input I, if f x ≠ g x then (2:ℤ) else 0 := by
    unfold gain
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    by_cases eq : f x = g x
    · simp [eq]
    rw [if_pos eq]
    unfold score
    split_ifs <;> omega
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at g'
  exact g'

/-- Transfer a finite sign estimate from a baseline to an altered label,
including an explicit exceptional set for allowed-budget violations. -/
theorem cost (T : UniformBarrier.Tree I) (f g : Input I → Bool)
    (exceptional excess : Finset (Input I)) (positive : 0 ≤ M)
    (left : SmallBias g E M univ T)
    (split : ∀ x ∈ E, x ∈ exceptional ∨ x ∈ excess ∨ L ≤ (T.tested x).card) :
    (M*gain T f - Fintype.card (Input I) -
      ((exceptional ∪ excess).card + 2*((univ.filter fun x => f x ≠ g x).card : ℤ))*M) * 2^L ≤
    (T.leaves : ℤ) * Fintype.card (Input I) * M := by
  have q := price (L := L) left positive (exceptional ∪ excess) (fun x hx => by
    simpa [or_assoc] using split x hx)
  apply le_trans _ q
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (distortion T f g) positive]

/-- The loss of u in the logarithm matters even when L grows only
linearly. The hypothesis is a lower bound on path mass of 2^(-u). -/
theorem exponent (T : UniformBarrier.Tree I) (mass :
    Fintype.card (Input I) ≤ 2^u * (deep T L).card) (width : D+u ≤ L) :
    2^D ≤ T.leaves := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Input I))
  calc
    _ ≤ 2^D*(2^u * (deep T L).card) := Nat.mul_le_mul_left _ mass
    _ = (deep T L).card * 2^(D+u) := by rw [pow_add]; ring
    _ ≤ (deep T L).card * 2^L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) width)
    _ ≤ T.leaves * Fintype.card (Input I) := deep_le T L

/-- A gap allowing for the variable-size activation and the later prefix.
The same residual score, including the guard correction, occurs on both sides. -/
theorem smaller {h : ℝ} {a b c v s g t : ℕ} (hh : 0 ≤ h)
    (size : t ≤ 1 + s + v + b)
    (common : s ≤ c)
    (sep : (a:ℝ) - (1+h)*b > h*c + (1+h)*(1+v) + g) :
    cutoff h g t < s + a := by
  by_contra! f
  have le := (cutoff_ok hh).mp f
  have m : (s:ℝ) ≤ c := by exact_mod_cast common
  have n : (t:ℝ) ≤ 1 + s + v + b := by exact_mod_cast size
  push_cast at le
  linarith only [le,sep,mul_le_mul_of_nonneg_left m hh,
    mul_le_mul_of_nonneg_left n (by linarith : 0 ≤ 1+h)]

end Direct.Peak
