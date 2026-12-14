import Specialization

/-! Central shifts of a word over the binary field. -/
namespace ArrayDivision
open Polynomial OddRectangle
noncomputable section
set_option maxHeartbeats 2000000
local notation "F" => ZMod 2

private theorem alternating (m : ℕ → ℕ → F) (s : ∀ i j, m i j=m j i)
    (z : ∀ i, m i i=0) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, m i j=0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,ih,z,zero_add,add_zero]
    rw [show (∑ i ∈ Finset.range n, m i n)=(∑ i ∈ Finset.range n, m n i)
      from Finset.sum_congr rfl (fun i _ => s i n)]
    exact cancel two _

private theorem paired (g : R) (c : ℕ)
    (deg : g.natDegree ≤ 2*c) (refl : ∀ j ≤ 2*c, g.coeff j=g.coeff (2*c-j))
    (ev : g.eval 1=0) : g.coeff c=0 := by
  have e : g.eval 1 = ∑ i ∈ Finset.range (2*c+1), g.coeff i := by
    rw [eval_eq_sum_range]
    simp only [one_pow,mul_one]
    exact Finset.sum_subset (Finset.range_mono (by omega))
      (fun i _ hi => coeff_eq_zero_of_natDegree_lt (by simp at hi; omega))
  rw [e,show 2*c+1=c+(c+1) by omega,Finset.sum_range_add] at ev
  have r : (∑ i ∈ Finset.range (c+1), g.coeff (c+i)) =
      ∑ i ∈ Finset.range (c+1), g.coeff i := by
    rw [← Finset.sum_range_reflect (fun i => g.coeff i)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [refl (c+i) (by omega),show 2*c-(c+i)=c+1-1-i by omega]
  rw [r,Finset.sum_range_succ,←add_assoc,cancel two,zero_add] at ev
  exact ev

private theorem column (g : R) (c : ℕ) (deg : g.natDegree ≤ 2*c)
    (refl : ∀ j ≤ 2*c, g.coeff j=g.coeff (2*c-j)) (i j : ℕ) :
    (g * X^i).coeff (c+j)=(g * X^j).coeff (c+i) := by
  rw [coeff_mul_X_pow',coeff_mul_X_pow']
  split_ifs
  · rw [refl _ (by omega),show 2*c-(c+j-i)=c+i-j by omega]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl

/-- If the product by an even-weight reciprocal word contains the
central translate, the translated word has even weight. -/
theorem central_shift (g a : R) (c : ℕ) (deg : g.natDegree ≤ 2*c)
    (refl : ∀ j ≤ 2*c, g.coeff j=g.coeff (2*c-j)) (ev : g.eval 1=0)
    (subset : ∀ j : ℕ, a.coeff j=1 → (g*a).coeff (c+j)=1) : a.eval 1=0 := by
  let m := fun i j : ℕ => a.coeff j * (a.coeff i * (g * X^i).coeff (c+j))
  have s : ∀ i j, m i j=m j i := by
    intro i j
    unfold m
    rw [column g c deg refl i j]; ring
  have z : ∀ i, m i i=0 := by
    intro i
    unfold m
    rw [coeff_mul_X_pow,paired g c deg refl ev,mul_zero,mul_zero]
  have each (j : ℕ) : a.coeff j=∑ i ∈ Finset.range (a.natDegree+1), m i j := by
    have sq : a.coeff j=a.coeff j * (g*a).coeff (c+j) := by
      have binary : ∀ x:F, x=0 ∨ x=1 := by decide +kernel
      rcases binary (a.coeff j) with l|l
      · rw [l,zero_mul]
      · rw [subset j l,mul_one]
    have sum : g*a = ∑ i ∈ Finset.range (a.natDegree+1), C (a.coeff i) * (g * X^i) := by
      conv => lhs; rhs; rw [as_sum_range_C_mul_X_pow a]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [sq,sum,finset_sum_coeff,Finset.mul_sum]
    simp only [m,coeff_C_mul]
  rw [eval_eq_sum_range]
  simp only [one_pow,mul_one]
  exact (Finset.sum_congr rfl (fun j _ => each j)).trans
    (Finset.sum_comm.trans (alternating m s z _))

#print axioms central_shift
end
end ArrayDivision
