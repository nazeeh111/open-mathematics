import Monotone.Interleave
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! Adaptive observation of independent blocks. Each local certificate
supplies M (current mean) and V (budget for the final second moment).
The payoff is the square of a sum of products of affine functions of M.
An internal node may choose any block as a function of previous answers. -/
namespace CubeTree.Moments

open Finset Function Interleave

variable {I J X : Type} [DecidableEq I] [Fintype J]

/-- An arbitrary finite sum of products of separate affine terms. -/
def linear (A B : I → J → ℚ) (m : I → X → ℚ)
    (S : Finset I) (x : I → X) (w : J → ℚ) : ℚ :=
  ∑ j, w j * ∏ i ∈ S, (A i j + B i j * m i (x i))

def cell (A B : I → J → ℚ) (m v : I → X → ℚ)
    (i : I) (z : X) (j k : J) :=
  A i j * A i k + (B i j * A i k + A i j * B i k) * m i z + B i j * B i k * v i z

def kernel (A B : I → J → ℚ) (m v : I → X → ℚ)
    (S : Finset I) (x : I → X) (w : J → ℚ) : ℚ :=
  ∑ j, ∑ k, w j * w k * ∏ i ∈ S, cell A B m v i (x i) j k

variable (A B : I → J → ℚ) (m v : I → X → ℚ) (S : Finset I)
    (x : I → X) (w : J → ℚ)

theorem decompose (i : I) (hi : i ∉ S) :
    kernel A B m v (insert i S) x w =
      kernel A B m v S x (fun j => w j * (A i j + B i j * m i (x i))) +
      (v i (x i) - (m i (x i))^2) * kernel A B m v S x (fun j => w j * B i j) := by
  unfold kernel
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [prod_insert hi]
  unfold cell
  ring

theorem dominates (good : ∀ i z, m i z ^ 2 ≤ v i z) :
    (linear A B m S x w)^2 ≤ kernel A B m v S x w := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    simp only [linear,kernel,prod_empty,mul_one,sq,sum_mul_sum]
    exact le_rfl
  | @insert i T hi ih =>
    rw [decompose A B m v T x w i hi]
    have identity : linear A B m (insert i T) x w =
        linear A B m T x (fun j => w j * (A i j + B i j*m i (x i))) := by
      simp only [linear,prod_insert hi,mul_assoc]
    rw [identity]
    have h := le_trans (sq_nonneg _) (ih (fun j => w j * B i j))
    exact (ih _).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (good _ _)) h))

theorem one_step (i : I) (l r : X)
    (good : ∀ i z, m i z ^ 2 ≤ v i z)
    (fair : m i l + m i r = 2 * m i (x i))
    (cost : v i l + v i r ≤ 2 * v i (x i)) :
    kernel A B m v S (update x i l) w + kernel A B m v S (update x i r) w ≤
      2 * kernel A B m v S x w := by
  have same (T : Finset I) (hi : i ∉ T) (j k : J) (z : X) :
      (∏ a ∈ T, cell A B m v a (update x i z a) j k) =
      ∏ a ∈ T, cell A B m v a (x a) j k := by
    apply prod_congr rfl
    intro a ha
    rw [update_of_ne (show a ≠ i by rintro rfl; contradiction)]
  by_cases hi : i ∈ S
  · have id : 2 * kernel A B m v S x w -
        (kernel A B m v S (update x i l) w + kernel A B m v S (update x i r) w) =
        (2 * v i (x i) - (v i l + v i r)) *
          kernel A B m v (S.erase i) x (fun j => w j * B i j) := by
      unfold kernel
      simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [← mul_prod_erase S _ hi, ← mul_prod_erase S _ hi, ← mul_prod_erase S _ hi]
      simp only [update_self, same (S.erase i) (by simp)]
      have aux : m i r = 2 * m i (x i) - m i l := by linarith
      simp only [cell,aux]
      ring
    apply sub_nonneg.mp
    rw [id]
    exact mul_nonneg (sub_nonneg.mpr cost)
      ((sq_nonneg _).trans (dominates A B m v (S.erase i) x _ good))
  · simp only [kernel, same S hi,two_mul]
    exact le_rfl

def payout (A B : I → J → ℚ) (m : I → X → ℚ) (S : Finset I) (w : J → ℚ) :
    Protocol I X → (I → X) → ℚ
| .done, y => linear A B m S y w ^ 2
| .step i l r u z, y =>
   (payout A B m S w u (update y i l) + payout A B m S w z (update y i r))/2

theorem adaptive (legal : I → X → X → X → Prop)
    (good : ∀ i z, m i z ^ 2 ≤ v i z)
    (fair : ∀ i y l r, legal i y l r → m i l + m i r = 2 * m i y)
    (cost : ∀ i y l r, legal i y l r → v i l + v i r ≤ 2 * v i y)
    (p : Protocol I X) (h : Allowed legal p x) :
    payout A B m S w p x ≤ kernel A B m v S x w := by
  induction p generalizing x with
  | done => exact dominates A B m v S x w good
  | step i l r a b ha hb =>
    obtain ⟨step,la,lb⟩ := h
    have hp := one_step A B m v S x w i l r good (fair _ _ _ _ step) (cost _ _ _ _ step)
    rw [payout]
    linarith only [hp,ha _ la,hb _ lb]

end CubeTree.Moments
