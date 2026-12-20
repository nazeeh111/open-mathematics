import Balance
import Mathlib.Data.Real.Basic

/-! The error after deleting coordinates, on two normalized rows.
The retained coordinates can be moved in arbitrary ways. -/

namespace Balance.Kernel
open Finset
noncomputable section

def F (x : ℝ) := x^2-x
def K (x y : ℝ) := |x-y| - F x - F y - 2/3
def direction (x y : ℝ) := if y ≤ x then (1 : ℝ) else -1
def lin (x y a : ℝ) := (a-x) * (direction x y - (2*x-1))
def bend (x y a b : ℝ) :=
  |a-b| - |x-y| - direction x y * ((a-x) - (b-y))

lemma corner {x y : ℝ} (h : x ≤ y) : K x y = 1/3 - x^2 - (1-y)^2 := by
  unfold K F
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

lemma sameOrder {x y a b : ℝ} (h : y ≤ x) (h' : b ≤ a) : bend x y a b = 0 := by
  simp only [bend, direction, if_pos h, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h')]
  ring

lemma residual_nonneg (x y a b : ℝ) : 0 ≤ bend x y a b := by
  unfold bend direction
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (a-b)]
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith [neg_le_abs (a-b)]

lemma upper (x y a b : ℝ) :
    bend x y a b ≤ 2 * (|a-x| + |b-y|) := by
  have h : |a-b| ≤ |a-x| + |x-y| + |b-y| := by
    rw [show a-b = (a-x + (x-y)) - (b-y) from by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  unfold bend direction
  split_ifs
  · linarith [neg_le_abs (a-x), le_abs_self (b-y)]
  · linarith [le_abs_self (a-x), neg_le_abs (b-y)]

lemma noBend {x y a b : ℝ} (h : |a-x| + |b-y| < |x-y|) : bend x y a b = 0 := by
  by_cases c : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr c)] at h
    exact sameOrder c (by linarith [neg_le_abs (a-x), le_abs_self (b-y)])
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0)] at h
    have e : a ≤ b := by linarith [le_abs_self (a-x), neg_le_abs (b-y)]
    rw [bend, direction, if_neg c, abs_of_nonpos (by linarith : x-y ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr e)]
    ring

lemma point {x y : ℝ} (h : x ≠ y) (a b : ℝ) :
    K a b - K x y = lin x y a + lin y x b + bend x y a b - (a-x)^2 - (b-y)^2 := by
  have e : direction y x = -direction x y := by
    rcases lt_or_gt_of_ne h with h|h
    · simp [direction, h.le, not_le.mpr h]
    · simp [direction, h.le, not_le.mpr h]
  unfold K F lin bend
  rw [e]
  ring

variable {T C : Type} [Fintype T] [Fintype C]

def response (x y a b : T → ℝ) :=
  (∑ i, lin (x i) (y i) (a i)) + (∑ i, lin (y i) (x i) (b i)) +
    (∑ i, bend (x i) (y i) (a i) (b i)) - (∑ i, (a i-x i)^2) - (∑ i, (b i-y i)^2)

/-- The full kernel sum is the sum on the retained and deleted symbols. -/
theorem deletion (x y a b : T → ℝ) (u v : C → ℝ) (h : ∀ i, x i ≠ y i) :
    (∑ i, K (a i) (b i)) - ((∑ i, K (x i) (y i)) + (∑ i, K (u i) (v i))) =
      -(∑ i, K (u i) (v i)) + response x y a b := by
  have he := sum_congr (s₁ := (univ : Finset T)) rfl
    (fun i _ => point (h i) (a i) (b i))
  simp only [sum_sub_distrib, sum_add_distrib] at he
  unfold response
  linarith

theorem normalization (x y : T → ℝ) (m c : ℝ)
    (hx : ∑ i, F (x i) = -m/6-c/12) (hy : ∑ i, F (y i) = -m/6-c/12)
    (hm : (Fintype.card T : ℝ) = m) :
    ∑ i, K (x i) (y i) = (∑ i, |x i-y i|) - (m+1)/3 + 1/3 + c/6 := by
  simp only [K, sum_sub_distrib, hx, hy, sum_const, card_univ, nsmul_eq_mul, hm]
  ring

end
end Balance.Kernel
