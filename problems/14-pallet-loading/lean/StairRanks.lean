import StairSampled
import Mathlib.Tactic.SplitIfs

/-! Sum the two losses over all residues of a fixed complete-block
index q. The elementary sum of a triangle of integer heights is
the floor of one quarter of the square of its base. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs

open Finset

def quarter (n : ℕ) := n^2/4

private theorem step (n : ℕ) : quarter (n+2)=quarter n+(n+1) := by
  unfold quarter
  rw [show (n+2)^2=n^2+4*(n+1) by ring,Nat.add_mul_div_left _ _ (by decide : 0<4)]

theorem quarter_sum (n : ℕ) :
    (∑ i ∈ range (n+1), min (n-i) i)=quarter n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · decide
    rcases n with _|n
    · decide
    change (∑ i ∈ range ((n+2)+1), min (n+2-i) i)=quarter (n+2)
    rw [sum_range_succ,sum_range_succ']
    have body (i) (hi : i ∈ range (n+1)) : min (n+2-(i+1)) (i+1)=min (n-i) i+1 := by
      have := mem_range.mp hi
      omega
    rw [sum_congr rfl body,sum_add_distrib,ih n (by omega),sum_const,smul_eq_mul,
      card_range,mul_one,step]
    omega

theorem shifted_sum (p q : ℕ) :
    (∑ e ∈ range (p+1), min (p-e) (e-q))=quarter (p-q) := by
  rcases le_or_gt q p with le|lt
  · have eq : p+1=q+(p-q+1) := by omega
    rw [eq,sum_range_add]
    have zero : (∑ i ∈ range q, min (p-i) (i-q))=0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      omega
    rw [zero,zero_add,← quarter_sum]
    refine sum_congr rfl fun i _ => ?_
    omega
  · rw [show p-q=0 by omega,show quarter 0=0 by decide]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    omega

theorem filled_sum (p q : ℕ) :
    (∑ e ∈ range (p+1), min (p-e) (e-q+1))=p+quarter (p-1-q) := by
  rcases p with _|p
  · simp [quarter]
  rw [sum_range_succ]
  have body (i) (hi : i ∈ range (p+1)) :
      min (p+1-i) (i-q+1)=1+min (p-i) (i-q) := by
    have := mem_range.mp hi
    omega
  rw [sum_congr rfl body,sum_add_distrib,shifted_sum,sum_const,smul_eq_mul,card_range,mul_one]
  simp

theorem fee_sum (p q : ℕ) :
    (∑ e ∈ range (p+1), ∑ r ∈ range (p+1), fee (p+1) q e r)=
      quarter (p-q)+p*(p+quarter (p-1-q)) := by
  have line (e : ℕ) : (∑ r ∈ range (p+1), fee (p+1) q e r)=
      min (p-e) (e-q)+p*min (p-e) (e-q+1) := by
    rw [sum_range_succ']
    simp [fee,bit,add_comm]
  rw [sum_congr rfl (fun e _ => line e),sum_add_distrib,← mul_sum,shifted_sum,filled_sum]

#print axioms quarter_sum
#print axioms shifted_sum
#print axioms filled_sum
#print axioms fee_sum
end PalletLoading.Support.Sampling.Profile.Stairs
