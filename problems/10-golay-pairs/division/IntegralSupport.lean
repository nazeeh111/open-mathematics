import LaurentDiv

/-! Integral coefficients of the quotient are forced to be signs and
zeros, and both product supports have exact disjoint representations. -/
namespace GolayDivision
open Finset
open scoped Pointwise
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section

theorem normProduct (u v e f : R) :
    model u v e f * rev (model u v e f) + mate u v e f * rev (mate u v e f) =
      (u*rev u+v*rev v)*(e*rev e+f*rev f) := by
  simp only [model,mate,map_sub,map_mul,map_add,double_rev]
  ring




private theorem first_subset (u v e f : R) :
    (model u v e f).support ⊆ (u.support+e.support) ∪ ((rev v).support+f.support) :=
  (Finsupp.support_sub).trans (Finset.union_subset_union
    (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))

private theorem second_subset (u v e f : R) :
    (mate u v e f).support ⊆ (v.support+e.support) ∪ ((rev u).support+f.support) :=
  (Finsupp.support_add).trans (Finset.union_subset_union
    (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))

/-- Each exponent has at most one summand representation in the two
listed signed products, including coincidences within each product. -/
def exactSum (a b c d : Finset ℤ) : Prop :=
  Disjoint (a+b) (c+d) ∧
  (((a : Set ℤ) ×ˢ (b : Set ℤ))).InjOn (fun p => p.1+p.2) ∧
  (((c : Set ℤ) ×ˢ (d : Set ℤ))).InjOn (fun p => p.1+p.2)


def energy (x : R) : ℤ := (x * rev x) 0

lemma at_zero (x : R) : energy x = ∑ i ∈ x.support, x i * x i := by
  rw [energy,mul_comm,revDot]
  simp

lemma card_energy (x : R) : (x.support.card:ℤ) ≤ energy x := by
  rw [at_zero]
  have le (i : ℤ) (hi : i∈x.support) : (1:ℤ)≤x i * x i := by
    have nz:=Finsupp.mem_support_iff.mp hi
    rcases lt_or_gt_of_ne nz with h|h
    · nlinarith [show x i ≤ -1 by omega]
    · nlinarith [show 1 ≤ x i by omega]
  simpa using sum_le_sum le

lemma energy_sign {x : R} (h : ternary x) : energy x = x.support.card := by
  rw [at_zero]
  calc
    _ = ∑ _ ∈ x.support, (1:ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      have ne := Finsupp.mem_support_iff.mp hi
      rcases h i with hi|hi|hi
      · rw [hi]; decide
      · contradiction
      · rw [hi]; decide
    _ = _ := by simp

lemma sign_energy {x : R} (h : energy x ≤ x.support.card) : ternary x := by
  intro i
  by_cases hi : i∈x.support
  · have le (j : ℤ) (hj : j∈x.support.erase i) : (1:ℤ)≤x j*x j := by
      have n:= Finsupp.mem_support_iff.mp (mem_of_mem_erase hj)
      rcases lt_or_gt_of_ne n with t|t
      · nlinarith [show x j≤ -1 by omega]
      · nlinarith [show 1≤x j by omega]
    have low := sum_le_sum le
    rw [at_zero, ←add_sum_erase _ _ hi] at h
    simp only [sum_const,nsmul_eq_mul,mul_one] at low
    have sz:=card_erase_add_one hi
    have sm : x i*x i ≤ 1 := by omega
    by_contra bad
    push_neg at bad
    rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hi) with t|t
    · nlinarith [show x i≤ -2 by omega]
    · nlinarith [show 2≤x i by omega]
  · right;left
    simpa using hi

theorem packed {n : ℕ} (hn : 0<n) {u v e f a b : R}
    (hu : ternary u) (hv : ternary v) (same : u.support=v.support)
    (gram : u*rev u+v*rev v=(n:R))
    (ha : ternary a) (hb : ternary b) (eq : a.support=b.support)
    (fa : a=model u v e f) (fb : b=mate u v e f) :
    ternary e ∧ ternary f ∧
    a.support=(u.support+e.support) ∪ ((rev v).support+f.support) ∧
    exactSum u.support e.support (rev v).support f.support ∧
    2*a.support.card=n*(e.support.card+f.support.card) := by
  have revCard : (rev v).support.card = u.support.card := by
    have p : (rev v).support = -v.support := by ext k; simp
    rw [p,same];simp
  have n2 : (n:ℤ)=2*(u.support.card:ℤ) := by
    have t := congrArg (fun w : R => w 0) gram
    change energy u+energy v=(n:R) 0 at t
    rw [energy_sign hu,energy_sign hv,←same,AddMonoidAlgebra.natCast_def] at t
    change _ = (Finsupp.single 0 (n:ℤ) : R) 0 at t
    rw [Finsupp.single_eq_same] at t
    omega
  have coeff : 2*(a.support.card:ℤ) = n*(energy e+energy f) := by
    have t:=normProduct u v e f
    rw [←fa,←fb,gram] at t
    have p:=congrArg (fun w : R => w 0) t
    change energy a+energy b=((n:R)*(e*rev e+f*rev f)) 0 at p
    rw [energy_sign ha, energy_sign hb,←eq, scalar] at p
    change _ = (n:ℤ)*(energy e+energy f) at p
    omega
  have sl:=first_subset u v e f
  rw [←fa] at sl
  have u1:=card_le_card sl
  have u2:=card_union_le (u.support+e.support) ((rev v).support+f.support)
  have u3:=@Finset.card_add_le ℤ _ _ u.support e.support
  have u4:=@Finset.card_add_le ℤ _ _ (rev v).support f.support
  rw [revCard] at u4
  have bd : a.support.card ≤ u.support.card*(e.support.card+f.support.card) := by
    rw [mul_add];omega
  have tot : energy e+energy f≤(e.support.card:ℤ)+f.support.card := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<n by omega)
    rw [←coeff,n2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bd) (by decide)
  have ce:=card_energy e
  have cf:=card_energy f
  have equal : 2*a.support.card=n*(e.support.card+f.support.card) := by
    have h : energy e+energy f=(e.support.card:ℤ)+f.support.card := by omega
    rw [h] at coeff
    exact_mod_cast coeff
  have size : n=2*u.support.card := by omega
  have sizes : a.support.card = u.support.card*e.support.card+u.support.card*f.support.card := by
    rw [size,mul_assoc,mul_add u.support.card] at equal
    omega
  refine ⟨sign_energy (by omega),sign_energy (by omega),
    eq_of_subset_of_card_le sl (by omega),?_,equal⟩
  refine ⟨card_union_eq_card_add_card.mp (by omega),card_add_iff.mp (by omega),
    card_add_iff.mp ?_⟩
  rw [revCard];omega

#print axioms packed
end
end GolayDivision
