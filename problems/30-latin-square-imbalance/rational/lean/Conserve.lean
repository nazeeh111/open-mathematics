import SignCost
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The common linear term, from conservation of the first two moments
of a permutation. We allow any folded coordinate with bounded error
in rank units. The last theorem gives the correction at two endpoints.
-/
namespace Balance.Inversion
open Finset
noncomputable section

variable {G : Type*} [Fintype G] {n : ℕ} (Q P : G ≃ Fin n)

def value (x : G) : ℝ := ((Q x).val : ℝ)
def diff (x : G) := value P x - value Q x

theorem mass : ∑ x, diff Q P x = 0 := by
  unfold diff value
  rw [sum_sub_distrib, Equiv.sum_comp P (fun i => (i.val : ℝ)),
    Equiv.sum_comp Q (fun i => (i.val : ℝ)), sub_self]

theorem second_moment :
    (∑ x, diff Q P x * (2 * value Q x)) = -(∑ x, (diff Q P x)^2) := by
  have hs : (∑ x, (value P x)^2) = ∑ x, (value Q x)^2 := by
    unfold value
    rw [Equiv.sum_comp P (fun i => (i.val : ℝ)^2),
        Equiv.sum_comp Q (fun i => (i.val : ℝ)^2)]
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  calc
    _ = ∑ x, ((value P x)^2 - (value Q x)^2) := by
      apply sum_congr rfl
      intro x _
      unfold diff
      ring
    _ = 0 := by rw [sum_sub_distrib, hs, sub_self]

theorem common_term_identity (Y : G → ℝ) (p : ℝ) :
    (∑ x, diff Q P x * (2 * (p * Y x) - p)) =
      ∑ x, (2 * diff Q P x * (p * Y x - value Q x) - (diff Q P x)^2) := by
  have h : (∑ x, diff Q P x * p) = 0 := by rw [← sum_mul, mass Q P, zero_mul]
  calc
    _ = ∑ x, (2 * diff Q P x * (p * Y x - value Q x) +
                diff Q P x * (2 * value Q x) - diff Q P x * p) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, h, sub_zero,
          second_moment Q P, ← sub_eq_add_neg, sum_sub_distrib]

theorem common_term_bound (Y : G → ℝ) (p R C : ℝ)
    (hd : ∀ x, |diff Q P x| ≤ R)
    (he : ∀ x, |p * Y x - value Q x| ≤ C) :
    |∑ x, diff Q P x * (2 * (p * Y x) - p)| ≤
    (Fintype.card G : ℝ) * (2 * R * C + R^2) := by
  rw [common_term_identity Q P]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : G, (2 * R * C + R^2) := by
      refine sum_le_sum ?_
      intro x _
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hd x) (by norm_num))
          (he x) (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hd x)))
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd x) _
    _ = _ := by simp

theorem two_ends (B T W V X Y eps delta : ℝ)
    (h1 : |W-X| ≤ eps) (h2 : |V-Y| ≤ eps)
    (h3 : |X+Y-(T-B)| ≤ delta) :
    |B+(W+V)-T| ≤ 2*eps+delta := by
  rw [abs_le] at *
  constructor <;> linarith

end
end Balance.Inversion
