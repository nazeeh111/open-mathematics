import Direct.ExplainFill

/-! The incidence count for terms that have lost at least half their variables. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short

variable {I E : Type}

theorem cs (B : Finset I) (f : I → ℕ) :
    (∑ i ∈ B, f i)^2 ≤ B.card * ∑ i ∈ B, (f i)^2 := by
  have one (i j : I) : 2 * f i * f j ≤ f i ^ 2 + f j ^ 2 := by
    have nn := sq_nonneg ((f i:ℤ) - f j)
    zify
    nlinarith only [nn]
  have bound : ∑ i ∈ B, ∑ j ∈ B, 2 * f i * f j ≤
      ∑ i ∈ B, ∑ j ∈ B, (f i ^ 2 + f j ^ 2) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => one i j))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← sum_mul] at bound
  linarith only [bound]

def occ (A : E → Finset I) (e : E) (i : I) : ℕ := if i ∈ A e then 1 else 0

def deg (V : Finset E) (A : E → Finset I) (i : I) := ∑ e ∈ V, occ A e i

variable [DecidableEq I]

theorem mass (P : Finset I) (A : E → Finset I) (e : E) :
    (∑ i ∈ P, occ A e i) = (P ∩ A e).card := by
  have eq : P.filter (fun i => i ∈ A e) = P ∩ A e := by ext; simp
  have dec (i) : occ A e i = if i ∈ A e then 1 else 0 := by
    by_cases hi : i ∈ A e <;> simp [occ,hi]
  simp [dec,← sum_filter,eq]

theorem cross (P : Finset I) (A : E → Finset I) (e j : E) :
    (∑ i ∈ P, occ A e i * occ A j i) = (P ∩ (A e ∩ A j)).card := by
  let g : E → Finset I := fun _ => A e ∩ A j
  have eq (i) : occ A e i * occ A j i = occ g e i := by
    by_cases h : i ∈ A e <;> by_cases k : i ∈ A j <;> simp [g,occ,h,k]
  simp_rw [eq]
  exact mass P g e

theorem degree_pair (V : Finset E) (P : Finset I) (A : E → Finset I) :
    (∑ i ∈ P, (deg V A i)^2) =
      ∑ e ∈ V, ∑ j ∈ V, (P ∩ (A e ∩ A j)).card := by
  simp only [deg,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simpa only [mul_comm] using cross P A e j

theorem degree_upper {t : ℕ} (V : Finset E) (P : Finset I) (A : E → Finset I)
    (width : ∀ e ∈ V, (A e).card ≤ t)
    (thin : ∀ e ∈ V, ∀ j ∈ V, e ≠ j → 256 * (A e ∩ A j).card ≤ t) :
    256 * (∑ i ∈ P, (deg V A i)^2) ≤ V.card * (V.card*t + 256*t) := by
  have localBound (e) (he : e ∈ V) (j) (hj : j ∈ V) :
      256 * (P ∩ (A e ∩ A j)).card ≤ t + (if e = j then 256*t else 0) := by
    by_cases h : e = j
    · subst j
      rw [if_pos rfl,inter_self]
      exact (Nat.mul_le_mul_left 256 ((card_le_card inter_subset_right).trans (width e he))).trans
        (Nat.le_add_left _ _)
    rw [if_neg h,add_zero]
    exact (Nat.mul_le_mul_left 256 (card_le_card inter_subset_right)).trans (thin e he j hj h)
  rw [degree_pair,mul_sum]
  have one (e) (he : e ∈ V) :
      256 * (∑ j ∈ V, (P ∩ (A e ∩ A j)).card) ≤ V.card*t + 256*t := by
    rw [mul_sum]
    simpa [sum_add_distrib,he] using sum_le_sum (localBound e he)
  simpa using sum_le_sum one

end Short

end Direct.Explain
