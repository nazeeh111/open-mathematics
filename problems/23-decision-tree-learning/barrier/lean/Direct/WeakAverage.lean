import Direct.WeakMoment
import Direct.WeakProjection

/-! Exact averaging over primary bits and the mass of useful anchors. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

/- Sum the bounds obtained after each primary assignment. The primary
inputs split into disjoint blocks. A specified assignment in each block
turns on the corresponding slot penalty. -/
variable {J : Type} [Fintype J]
variable {I : J → Type} [∀ j, Fintype (I j)]

def weight (w : ∀ j, I j) (p : J → ℚ) (j : J) (u : I j) : ℚ :=
  if u = w j then 1 - p j else 1

omit [Fintype J] in
theorem weight_sum (w : ∀ j, I j) (p : J → ℚ) (j : J) :
    ∑ u, weight w p j u = Fintype.card (I j) - p j := by
  have h (u : I j) : weight w p j u = 1 - if u = w j then p j else 0 := by
    by_cases e : u = w j <;> simp [weight,e]
  simp only [h,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,
    sum_ite_eq',mem_univ,if_true]

theorem free_primary (w : ∀ j, I j) (p : J → ℚ)
    (F : (∀ j, I j) → ℚ) {V : ℚ} (h : ∀ u, |F u| ≤ V * ∏ j, weight w p j (u j)) :
    |∑ u, F u| ≤ V * ∏ j, (Fintype.card (I j) - p j) := by
  apply (abs_sum_le_sum_abs F univ).trans
  apply le_trans (sum_le_sum fun u _ => h u)
  rw [← mul_sum,← Fintype.prod_sum (weight w p)]
  simp_rw [weight_sum]
  exact le_rfl

theorem primary_bound (w : ∀ j, I j) (p : J → ℚ)
    (F : (∀ j, I j) → ℚ) {V z : ℚ} (hv : 0 ≤ V)
    (hp : ∀ j, p j ≤ Fintype.card (I j))
    (hz : ∀ j, Fintype.card (I j) * z ≤ p j)
    (h : ∀ u, |F u| ≤ V * ∏ j, weight w p j (u j)) :
    |∑ u, F u| ≤ V * (Fintype.card (∀ j, I j)) * (1-z)^Fintype.card J := by
  apply (free_primary w p F h).trans
  have u : (∏ j, (Fintype.card (I j) - p j)) ≤
      ∏ j, (Fintype.card (I j) * (1-z)) := by
    apply prod_le_prod (fun j _ => sub_nonneg.mpr (hp j))
    intro j _
    linarith [hz j]
  rw [prod_mul_distrib,prod_const,card_univ] at u
  rw [Fintype.card_pi,Nat.cast_prod,mul_assoc]
  exact mul_le_mul_of_nonneg_left u hv

/-- Correct predictions have sign 1, wrong ones have sign −1. -/
theorem advantage {X : Type} [Fintype X] (f g : X → Bool) (v : ℚ)
    (h : (((univ : Finset X).filter (fun x => f x ≠ g x)).card : ℚ)
      ≤ Fintype.card X * (1/2 - v)) :
    Fintype.card X * (2 * v) ≤ ∑ x, (if f x = g x then (1:ℚ) else -1) := by
  have e (x : X) : (if f x = g x then (1:ℚ) else -1) =
      1 - 2 * if f x ≠ g x then 1 else 0 := by
    by_cases q : f x = g x <;> simp [q]
    norm_num
  simp only [e,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,← mul_sum,sum_boole]
  linarith

/-- An extractable cell contains at least one regular anchor and contributes
at most its mass. On the remaining light cells only the signed sum is small.
No pointwise assumptions are made on them. -/
theorem good_mass {C : Type} [Fintype C] (N v : ℚ)
    (corr mass good tail : C → ℚ) (rare : ℚ)
    (big : N*(2*v) ≤ ∑ i, corr i)
    (total : ∑ i, mass i = N) (expensive : ∑ i, tail i ≤ N*(v/4))
    (bad : rare ≤ N*(v/4))
    (local_bound : ∀ i, corr i ≤ good i + tail i + (v/2)*mass i) :
    N*v ≤ (∑ i, good i) - rare := by
  have e := big.trans (sum_le_sum fun i _ => local_bound i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total] at e
  linarith

end Direct.Weak
