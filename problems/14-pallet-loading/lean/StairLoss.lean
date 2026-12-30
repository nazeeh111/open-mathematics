import StairQuota
import StairChart

/-! An upper bound at every vertical count. If the first loss is
unpaid, then every row has bounded total count. The marked rows
control the final partial level, and all rows together control
the number of complete levels needed for that partial level. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset Progression

variable {ι : Type} {S T : Finset ι} {B : ι → Band}
  {d g q e r k l u v W h : ℕ}

private theorem cost (p : Trace W d u v k l S T B) :
    u*(k*d)+v*(l*(d+1))≤height d*W := by
  have total : (∑ t ∈ range (height d), (u*active S B d t+v*active T B (d+1) t))≤
      ∑ _t ∈ range (height d), W := sum_le_sum fun t _ => p.capacity t
  rwa [sum_add_distrib,← mul_sum,← mul_sum,area_total p.insideH p.hor,
    area_total p.insideV p.ver,sum_const,smul_eq_mul,card_range] at total

private theorem initial (a : Quota d g q e r)
    (p : Trace (columns d g) d d (d-1) k (vertical d q e+r) S T B) :
    k+r≤horizontal d g q e := by
  have eq : (d-1)*(d+1)+1=d*d := by
    linarith only [congrArg (fun z => z*(d+1)) a.toScale.step]
  have small : d*e+r<d*d := by
    have t := Nat.mul_le_mul_left d a.stepSize
    rw [Nat.mul_succ] at t
    have := a.remainder
    omega
  apply le_of_not_gt
  intro bad
  have money := Nat.mul_le_mul_left (d*d) bad
  rw [Nat.mul_succ] at money
  linarith only [money,small,a.area,cost p,congrArg (fun z => z*r) eq]

private theorem per_row (a : Quota d g q e r)
    (p : Trace (columns d g) d d (d-1) k (vertical d q e+r) S T B)
    (bill : k+r+h=horizontal d g q e) (small : e+h<d-1)
    (t : ℕ) (ht : t ∈ range (height d)) :
    active T B (d+1) t≤peak d q e+h ∧
    active S B d t+active T B (d+1) t≤(d-1)*g+q := by
  have floor : fixedCols d g q e≤active S B d t+h := by
    have z := p.cover a.toScale.hd t (mem_range.mp ht)
    apply le_of_not_gt
    intro bad
    have m := Nat.mul_le_mul_left d bad
    rw [Nat.mul_succ] at m
    linarith only [a.balance,z,m,a.remainder,congrArg (fun x => d*x) bill,
      congrArg (fun x => x*r) a.toScale.step]
  have cap : active T B (d+1) t≤peak d q e+h := by
    apply le_of_not_gt
    intro bad
    have b := Nat.mul_le_mul_left (d-1) bad
    rw [Nat.mul_succ] at b
    linarith only [b,Nat.mul_le_mul_left d floor,p.capacity t,a.weight,small,
      congrArg (fun x => x*h) a.toScale.step]
  refine ⟨cap,?_⟩
  apply le_of_not_gt
  intro bad
  have m := Nat.mul_le_mul_left d bad
  rw [Nat.mul_succ] at m
  have old := p.capacity t
  unfold columns at old
  unfold peak at cap
  linarith only [m,old,cap,small,a.toScale.step,
    congrArg (fun x => x*active T B (d+1) t) a.toScale.step]

private theorem residual (a : Quota d g q e r)
    (p : Trace (columns d g) d d (d-1) k (vertical d q e+r) S T B)
    (bill : k+r+h=horizontal d g q e) (small : e+h<d-1) : e-q+bit r≤h := by
  have marked : (∑ t ∈ marks d, active T B (d+1) t)≤∑ _t ∈ marks d, (peak d q e+h) :=
    sum_le_sum fun i hi => (per_row a p bill small i (marks_sub d hi)).1
  rw [p.marked,sum_const,smul_eq_mul,mark_card,vertical,mul_add d (peak d q e)] at marked
  have total : (∑ t ∈ range (height d), (active S B d t+active T B (d+1) t))≤
      ∑ _t ∈ range (height d), ((d-1)*g+q) :=
    sum_le_sum fun i hi => (per_row a p bill small i hi).2
  rw [sum_add_distrib,area_total p.insideH p.hor,area_total p.insideV p.ver,
    sum_const,smul_eq_mul,card_range] at total
  have units : d*e+r≤d*(q+h) := by
    linarith only [total,a.square,congrArg (fun x => d*x) bill]
  unfold bit
  split
  · have le := Nat.le_of_mul_le_mul_left
      (show d*e≤d*(q+h) by omega) a.toScale.hd
    omega
  · rename_i ne
    have high : e<q+h := by
      apply lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_left d bad
      omega
    have positive : 0<h := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z,mul_zero] at marked
      omega
    omega

theorem Quota.necessary (a : Quota d g q e r)
    (f : RealSplit (width d g) (board d g) (short d g) (long d g) k (vertical d q e+r)) :
    feasible d g q e r k := by
  obtain ⟨_,_,_,p⟩ := trace_real (Scale.ha _ _) (Scale.hb _ _) a.toScale.left a.toScale.right f
  obtain ⟨h,bill⟩ := Nat.exists_eq_add_of_le (initial a p)
  rw [feasible,bill]
  apply Nat.add_le_add_left
  rcases le_or_gt (d-1-e) h with paid|short
  · exact (min_le_left _ _).trans paid
  · exact (min_le_right _ _).trans (residual a p bill.symm (by omega))

#print axioms Quota.necessary
end PalletLoading.Support.Sampling.Profile.Stairs
