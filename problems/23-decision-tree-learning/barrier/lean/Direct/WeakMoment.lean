import Direct.WeakInner
import Mathlib.Tactic.FieldSimp

/-! Weighted character bound for any joint distribution of disjoint requests. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

variable {B : Type} [Fintype B]
/-- The phase is +1 when this requested bit matches. -/
def hitSign (b : Bool) : ℚ := if b then 1 else -1

def mon (y : B → Bool) (S : Finset B) := ∏ j ∈ S, hitSign (y j)

def cost (n : ℕ) : ℚ := 1 / (2 * 2^n)

def coeff (S : Finset B) : ℚ :=
  (if S = ∅ then 1 else 0) - cost (Fintype.card B)

def penalty (y : B → Bool) : ℚ :=
  if ∀ j, y j = true then 1/2 else 1

theorem cost_le (n : ℕ) : 0 ≤ cost n ∧ cost n ≤ 1/2 := by
  have hp : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
  unfold cost
  constructor
  · exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith))
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

theorem point_expansion (y : B → Bool) :
    (∑ S : Finset B, mon y S) =
      if ∀ j, y j = true then (2:ℚ)^Fintype.card B else 0 := by
  have h := prod_one_add (f := fun j => hitSign (y j)) univ
  rw [powerset_univ] at h
  unfold mon
  rw [← h]
  have step (j : B) : 1 + hitSign (y j) = if y j = true then 2 else 0 := by
    cases v : y j <;> norm_num [hitSign]
  simp only [step,Fintype.prod_ite_zero,prod_const,card_univ]

theorem soft_expansion (y : B → Bool) :
    penalty y = ∑ S : Finset B, coeff S * mon y S := by
  simp only [coeff,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,← mul_sum,point_expansion]
  have z : mon y ∅ = 1 := by simp [mon]
  rw [z]
  unfold penalty cost
  split
  · field_simp
    ring
  · ring

theorem mass_equation (r : ℚ) :
    (∑ S : Finset B, |coeff S| * r^S.card) =
      1 - 2 * cost (Fintype.card B) + cost (Fintype.card B)*(1+r)^Fintype.card B := by
  have s := cost_le (Fintype.card B)
  have h (S : Finset B) : |coeff S| * r^S.card =
      (if S = ∅ then 1 - 2 * cost (Fintype.card B) else 0) +
      cost (Fintype.card B) * r^S.card := by
    by_cases h : S = ∅
    · subst S
      simp only [coeff,if_true,card_empty,pow_zero,mul_one,abs_of_nonneg
        (show 0 ≤ 1 - cost (Fintype.card B) by linarith)]
      ring
    simp [coeff,h,abs_of_nonneg s.1]
  have q := prod_one_add (f := fun _ : B => r) univ
  simp only [powerset_univ,prod_const,card_univ] at q
  simp only [h,sum_add_distrib,← mul_sum,← q,sum_ite_eq',mem_univ,if_true]

theorem mass_bound (r : ℚ) (hr : (1+r)^Fintype.card B ≤ 3/2) :
    (∑ S : Finset B, |coeff S| * r^S.card) ≤ 1 - cost (Fintype.card B)/2 := by
  rw [mass_equation]
  have h := mul_le_mul_of_nonneg_left hr (cost_le (Fintype.card B)).1
  linarith

variable {J X : Type} [Fintype J] [Fintype X]
variable {I : J → Type} [∀ i, Fintype (I i)]

/-- A product over rows needs mixed moments for just one subset of each row. -/
theorem tensor_bound {a : ∀ j, I j → ℚ} {f : ∀ j, I j → X → ℚ}
    {w : ∀ j, I j → ℚ}
    (hb : ∀ S : ∀ j, I j, |∑ x, ∏ j, f j (S j) x| ≤
      (Fintype.card X : ℚ) * ∏ j, w j (S j)) :
    |∑ x : X, ∏ j : J, ∑ i : I j, a j i * f j i x| ≤
      (Fintype.card X : ℚ) * ∏ j, ∑ i : I j, |a j i| * w j i := by
  simp_rw [Fintype.prod_sum,prod_mul_distrib]
  rw [sum_comm,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro S _
  rw [← mul_sum,abs_mul,abs_prod]
  apply le_trans (mul_le_mul_of_nonneg_left (hb S) (prod_nonneg fun _ _ => abs_nonneg _))
  exact le_of_eq (by ring)

theorem soft_moment (y : ∀ j, X → I j → Bool) (r : ℚ) (hr : 0 ≤ r)
    (hw : ∀ j, (1+r)^Fintype.card (I j) ≤ 3/2)
    (hb : ∀ S : ∀ j, Finset (I j), |∑ x, ∏ j, mon (y j x) (S j)| ≤
      (Fintype.card X : ℚ) * r^(∑ j, (S j).card)) :
    |∑ x : X, ∏ j, penalty (y j x)| ≤
      (Fintype.card X : ℚ) * ∏ j, (1 - cost (Fintype.card (I j))/2) := by
  have t := tensor_bound (I := fun j => Finset (I j))
    (a := fun _ S => coeff S) (f := fun j S x => mon (y j x) S)
    (w := fun _ S => r^S.card) (by
      intro S
      rw [prod_pow_eq_pow_sum]
      exact hb S)
  simp_rw [← soft_expansion] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
      (fun j _ => mass_bound _ (hw j))) (by positivity))

end Direct.Weak
