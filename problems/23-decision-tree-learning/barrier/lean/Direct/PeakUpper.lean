import Direct.PeakCompile
import Mathlib.Data.Real.Archimedean

/-! Finite stage counts for exact output under additive and relative degree slack. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

/-- Cutoff for relative slack h and additive slack g. -/
def cutoff (h : ℝ) (g m : ℕ) := m+g+⌊h*m⌋₊

theorem increasing {h : ℝ} (g : ℕ) (hh : 0 ≤ h) : Monotone (cutoff h g) := by
  intro a b ab
  exact Nat.add_le_add (Nat.add_le_add_right ab _)
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast ab) hh))

theorem cutoff_ok {h : ℝ} {n g m : ℕ} (hh : 0 ≤ h) :
    n ≤ cutoff h g m ↔ (n : ℝ) ≤ (1+h)*m+g := by
  have le := Nat.floor_le (mul_nonneg hh (Nat.cast_nonneg m))
  have lt := Nat.lt_floor_add_one (h*m)
  constructor
  · intro hn
    unfold cutoff at hn
    have a : (n : ℝ) ≤ m+g+(⌊h*m⌋₊ : ℝ) := by exact_mod_cast hn
    linarith
  intro hn
  by_contra bad
  have a : cutoff h g m + 1 ≤ n := Nat.lt_of_not_ge bad
  unfold cutoff at a
  have b : (m : ℝ)+g+(⌊h*m⌋₊ : ℝ)+1 ≤ n := by exact_mod_cast a
  linarith

theorem additive (g t : ℕ) : rangeEnd (cutoff 0 g) t = t*(g+1)+1 := by
  induction t with
  | zero => simp [rangeEnd]
  | succ t ih =>
    rw [rangeEnd,ih,cutoff]
    simp only [zero_mul,Nat.floor_zero,add_zero]
    ring

theorem geometric {h : ℝ} (hh : 0 ≤ h) (g t : ℕ) :
    (1+h/2)^t*(g+1 : ℝ) ≤ h*rangeEnd (cutoff h g) t+((g : ℝ)+1) := by
  induction t with
  | zero =>
    rw [rangeEnd,pow_zero,one_mul,Nat.cast_one,mul_one]
    exact le_add_of_nonneg_left hh
  | succ t ih =>
    let m := rangeEnd (cutoff h g) t
    have step : (1+h/2)*m + ((g : ℝ)+1)/2 ≤ (cutoff h g m+1 : ℕ) := by
      unfold cutoff
      push_cast
      have lt := Nat.lt_floor_add_one (h*m)
      have a := Nat.cast_nonneg (α := ℝ) ⌊h*m⌋₊
      have b := Nat.cast_nonneg (α := ℝ) g
      linarith
    rw [pow_succ',mul_assoc,rangeEnd]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+h/2))
    have b := mul_le_mul_of_nonneg_left step hh
    change (1+h/2)*(h*m+(g+1 : ℝ)) ≤ h*(cutoff h g m+1 : ℕ)+(g+1 : ℝ)
    linarith

variable {I : Type} [Fintype I] [DecidableEq I]

def enough (h : ℝ) (g t d : ℕ) :=
  (h = 0 ∧ d ≤ t*(g+1)) ∨
  h*d+((g : ℝ)+1) < (1+h/2)^t*(g+1 : ℝ)

theorem stages {h : ℝ} {g t d : ℕ} (hh : 0 ≤ h) (s : enough h g t d) :
    d < rangeEnd (cutoff h g) t := by
  rcases s with ⟨rfl,s⟩ | s
  · rw [additive]
    exact Nat.lt_succ_of_le s
  by_contra! b
  have b' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr b) hh
  linarith [geometric hh g t]

theorem exact_upper (K : Type) [Field K] (T : UniformBarrier.Tree I)
    {h : ℝ} {g t : ℕ} (hh : 0 ≤ h) (s : enough h g t (height T)) :
    ∃ U : UniformBarrier.Tree I, (∀ x, U.run x = T.run x) ∧
      follows (cutoff h g) (observe K T) U ∧ height U ≤ t*height T ∧ U.leaves ≤ 2^(t*height T) :=
  simulation K T t (increasing g hh) (stages hh s)

end Direct.Peak
