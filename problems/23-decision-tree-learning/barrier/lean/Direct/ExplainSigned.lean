import Direct.ExplainLoads

/-! A joint load bound for tested coordinates and tested zeros. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Plane

variable {I G L : Type} [DecidableEq I] [Fintype G] [Nonempty G]

/-- The suffix must avoid the zeros Z. The guard avoids every tested
coordinate in S. These loads are controlled in the same group. -/
theorem weighted (W : G → Finset I) (S Z : Finset I) (k : ℕ)
    (groups : ∀ i, (univ.filter fun g => i ∈ W g).card ≤ 1) :
    ∃ g, Fintype.card G * (k*(Z ∩ W g).card + (S ∩ W g).card)
      ≤ k*Z.card + S.card := by
  have bound (A : Finset I) : (∑ j, (A ∩ W j).card) ≤ A.card := by
    simp_rw [← Short.mass]
    rw [sum_comm]
    have le (i : I) (_ : i ∈ A) : ∑ j, Short.occ W j i ≤ 1 := by
      have e (j) : Short.occ W j i = if i ∈ W j then 1 else 0 := by
        by_cases h : i ∈ W j <;> simp [Short.occ,h]
      simp only [e,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact groups i
    simpa using sum_le_sum le
  obtain ⟨g,_,small⟩ := exists_min_image univ
    (fun j => k*(Z ∩ W j).card + (S ∩ W j).card) univ_nonempty
  refine ⟨g,?_⟩
  have z := sum_le_sum small
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at z
  rw [sum_add_distrib,← mul_sum] at z
  exact z.trans (Nat.add_le_add (Nat.mul_le_mul_left k (bound Z)) (bound S))

variable [Fintype L] [Nonempty L]

theorem signed_location (W : G → Finset I) (A : G → L → Finset I)
    {s u v q k : ℕ}
    (groups : ∀ i, (univ.filter fun g => i ∈ W g).card ≤ 1)
    (lines : ∀ g i, (univ.filter fun l => i ∈ A g l).card ≤ q)
    (inside : ∀ g l, A g l ⊆ W g)
    (sizeG : (k+2)*s < Fintype.card G * k * (u+1))
    (sizeL : (k+2)*s*q ≤ Fintype.card G * (Fintype.card L * v))
    (S Z : Finset I) (tested : S.card ≤ 2*s) (zeros : Z.card ≤ s) :
    ∃ g l, (Z ∩ W g).card ≤ u ∧ (S ∩ A g l).card ≤ v := by
  obtain ⟨g,h⟩ := weighted W S Z k groups
  have cap : Fintype.card G * (k*(Z ∩ W g).card + (S ∩ W g).card) ≤ (k+2)*s := by
    rw [add_mul]
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left k zeros) tested)
  have weight : Fintype.card G * k * (Z ∩ W g).card ≤ (k+2)*s := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans cap
  have gz : (Z ∩ W g).card ≤ u := by
    have nz := Nat.lt_of_mul_lt_mul_left (weight.trans_lt sizeG)
    omega
  obtain ⟨l,hl⟩ := light (A g) (S ∩ W g) (fun i _ => lines g i)
  rw [inter_assoc,inter_eq_right.mpr (inside g l)] at hl
  have tested' : Fintype.card G * (S ∩ W g).card ≤ (k+2)*s :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans cap
  have le := Nat.mul_le_mul_right q tested'
  rw [mul_assoc] at le
  have e := Nat.le_of_mul_le_mul_left (le.trans sizeL) Fintype.card_pos
  exact ⟨g,l,gz,Nat.le_of_mul_le_mul_left (hl.trans e) Fintype.card_pos⟩

end Plane

end Direct.Explain
