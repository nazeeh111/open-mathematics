import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer moment obstruction

There are no denominators. The hypotheses concern counts on any finite
sample space. They allow the fourth falling moment to exceed its binomial
value, as can happen for a dependent quadruple of normals.
-/
namespace AJT.Surplus
open Finset

def fall2 (x : ℤ) := x * (x-1)
def fall3 (x : ℤ) := fall2 x * (x-2)
def fall4 (x : ℤ) := fall3 x * (x-3)
def cubic (p a : ℤ) := fall3 a - 5*p*fall2 a + 12*p^2*(a-p)

lemma cubic_step (p a : ℤ) (hp : 4 ≤ p) : cubic p a < cubic p (a+1) := by
  unfold cubic fall3 fall2
  nlinarith [sq_nonneg (6*a - (10*p+3)), mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ 44*p+116 by omega)]

lemma cubic_neg (p a : ℤ) (hp : 4 ≤ p) (h : a ≤ 2*p) : cubic p a < 0 := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, a + (d : ℤ) = 2*p := ⟨(2*p-a).toNat,by omega⟩
  have hle : ∀ k : ℕ, cubic p a ≤ cubic p (a+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (cubic_step p _ hp).le
  have e := hle d
  rw [hd] at e
  apply lt_of_le_of_lt e
  have endval : cubic p (2*p) = -2*p*(p-2) := by unfold cubic fall3 fall2; ring
  rw [endval]
  exact mul_neg_of_neg_of_pos (by omega) (by omega)

def test (m x : ℤ) := (m-x)*(x-1)*(x-3)*(x-4)

theorem test_nonneg (m x : ℤ) (l : 1 ≤ x) (h : x ≤ m) : 0 ≤ test m x := by
  have e : 0 ≤ (x-3)*(x-4) := by
    by_cases hx : x ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  unfold test
  rw [mul_assoc ((m-x)*(x-1))]
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) e

private lemma test_expand (m x : ℤ) : test m x =
    -fall4 x + (m+2)*fall3 x - (5*m+2)*fall2 x + 12*m*x - 12*m := by
  unfold test fall4 fall3 fall2
  ring

theorem four_moments {X : Type} [Fintype X] [Nonempty X]
    (p m : ℤ) (hp : 4 ≤ p) (hm : 1 ≤ m)
    (N : X → ℤ) (covered : ∀ x, 1 ≤ N x) (size : ∀ x, N x ≤ m)
    (one : p * ∑ x, N x = (Fintype.card X : ℤ) * m)
    (two : p^2 * ∑ x, fall2 (N x) = (Fintype.card X : ℤ) * fall2 m)
    (three : p^3 * ∑ x, fall3 (N x) = (Fintype.card X : ℤ) * fall3 m)
    (four : (Fintype.card X : ℤ) * fall4 m ≤ p^4 * ∑ x, fall4 (N x)) :
    2*p+2 ≤ m := by
  by_contra no
  have a : 0 ≤ ∑ x, test m (N x) :=
    sum_nonneg (fun x _ => test_nonneg _ _ (covered x) (size x))
  simp only [test_expand, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
    ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul] at a
  have b : 0 ≤ (Fintype.card X : ℤ) * m * (p-1) * cubic p (m-1) := by
    unfold cubic fall4 fall3 fall2 at *
    linear_combination p^4 * a + four + (p*(m+2))*three - (p^2*(5*m+2))*two +
      (p^3*(12*m))*one
  have hc : 0 < (Fintype.card X : ℤ) := by exact_mod_cast Fintype.card_pos
  have c := cubic_neg p (m-1) hp (by omega)
  exact not_lt_of_ge b (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos hc (by omega)) (by omega)) c)

#print axioms four_moments
end AJT.Surplus
