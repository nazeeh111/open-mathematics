import QuaternaryFilterEquation
import Mathlib.Algebra.Polynomial.Coeff

namespace QuaternaryPolynomialLift
open scoped BigOperators
open Polynomial QuaternaryShiftGram QuaternaryBlockSigns QuaternaryLiftEnergy QuaternaryFilterEquation

noncomputable def rowPolynomial (n p : ℕ) (x : Golay.Row) : Polynomial (ZMod p) :=
  ∑ i ∈ Finset.range n, monomial i (x i : ZMod p)

/-- With shifts j and d-j these are respectively W and its width-d reversal. -/
noncomputable def taps (p : ℕ) (support : Finset ℤ) (shift : ℤ → ℤ) (w : support → ZMod p) :
    Polynomial (ZMod p) := ∑ j : support, X^(shift j).toNat * C (w j)

def equation (n p : ℕ) (a b : Golay.Row) (d : ℤ) (support : Finset ℤ)
    (u : ZMod p) (w : support → ZMod p) : Prop :=
  rowPolynomial n p a * taps p support (fun j => d-j) w =
    C u * (rowPolynomial n p b * taps p support id w)

private theorem row_coeff (n p : ℕ) (x : Golay.Row) (k : ℕ) :
    (rowPolynomial n p x).coeff k=if k<n then (x k:ZMod p) else 0 := by
  simp [rowPolynomial,finset_sum_coeff,coeff_monomial]

private theorem shift_coeff (n p : ℕ) (x : Golay.Row) (s : ℤ) (hs : 0≤s) (w : ZMod p) (k : ℕ) :
    (rowPolynomial n p x*(X^s.toNat*C w)).coeff k=(pad n (extend x) ((k:ℤ)-s):ZMod p)*w := by
  rw [←mul_assoc,coeff_mul_C,coeff_mul_X_pow']
  by_cases lo : s.toNat≤k
  · rw [if_pos lo,row_coeff]
    have index : ((k:ℤ)-s).toNat=k-s.toNat := by omega
    by_cases hi : k-s.toNat<n
    · rw [if_pos hi,pad,if_pos (by omega),extend,index]
    · rw [if_neg hi,pad,if_neg (by omega),Int.cast_zero]
  · rw [if_neg lo,pad,if_neg (by omega),Int.cast_zero]

private theorem product_coeff (n p : ℕ) (x : Golay.Row) (support : Finset ℤ) (shift : ℤ → ℤ)
    (hs : ∀ j∈support, 0≤shift j) (w : support → ZMod p) (k : ℕ) :
    (rowPolynomial n p x*taps p support shift w).coeff k =
      ∑ j : support, (pad n (extend x) ((k:ℤ)-shift j):ZMod p)*w j := by
  unfold taps
  rw [Finset.mul_sum,finset_sum_coeff]
  exact Finset.sum_congr rfl fun j _ => shift_coeff _ _ _ _ (hs j j.2) _ _

theorem zero_coefficients (n p : ℕ) (a b : Golay.Row) (d : ℤ) (support : Finset ℤ)
    (bounds : ∀ j∈support, 0≤j ∧ j≤d) (u : ZMod p) (w : support → ZMod p)
    (h : equation n p a b d support u w) (t : ℤ) :
    coefficient n d support a b p u w t=0 := by
  by_cases pos : 0≤t
  · lift t to ℕ using pos
    have eq:=congrArg (fun f : Polynomial (ZMod p) => f.coeff t) h
    change (rowPolynomial n p a*taps p support (fun j => d-j) w).coeff t =
      (C u*(rowPolynomial n p b*taps p support id w)).coeff t at eq
    rw [coeff_C_mul,product_coeff _ _ _ _ _ (fun j hi => sub_nonneg.mpr (bounds j hi).2),
      product_coeff n p b support id (fun j hi => (bounds j hi).1)] at eq
    unfold coefficient red
    simp only [Int.cast_neg,mul_neg,←sub_eq_add_neg,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    exact sub_eq_zero.mpr eq
  · unfold coefficient
    apply Finset.sum_eq_zero
    intro j _
    have bds:=bounds j j.2
    have h₁ : ¬(0≤t-(d-j) ∧ t-(d-j)<n) := by omega
    have h₂ : ¬(0≤t-j ∧ t-j<n) := by omega
    simp only [pad,if_neg h₁,if_neg h₂,red,neg_zero,Int.cast_zero,mul_zero,add_zero,zero_mul]

/-- From actual polynomial equality, ordinary binary complementarity and any
odd Gaussian lifts of the scaled nonzero terms, derive the short-lift bound. -/
theorem polynomial_short_lift (n : ℕ) [NeZero n] (a b : Golay.Row) (d : ℤ) (support : Finset ℤ)
    (bounds : ∀ j∈support, 0≤j ∧ j≤d) (ha : Golay.binary n a) (hb : Golay.binary n b)
    (hc : Golay.complementary n a b) (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (u scalar : ZMod p) (root : u*u= -1) (w : support → ZMod p)
    (eq : equation n p a b d support u w) (h : support → Gaussian)
    (lifted : ∀ j, red p u (h j)=scalar*w j) (odd : (∑ j, red 2 1 (h j))=1) :
    (p:ℤ)≤∑ j, norm (h j) := by
  let s:=support ∪ support.image (fun j => d-j)
  have cover (j : ℤ) (hj : j∈support) : d-j∈s ∧ j∈s :=
    ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩),Finset.mem_union_left _ hj⟩
  apply golay_short_lift n s support a b d ha hb hc cover p u scalar root w h _ lifted odd
  exact normalized_dependency n s support a b d ha hb cover p hp u root w
    (zero_coefficients n p a b d support bounds u w eq)

/-- The equality case at the same original polynomial input, simultaneously
for every position and common sign assignment of the covered block set. -/
theorem polynomial_equality_shell (n : ℕ) [NeZero n] (a b : Golay.Row) (d : ℤ) (s support : Finset ℤ)
    (bounds : ∀ j∈support, 0≤j ∧ j≤d) (cover : ∀ j∈support, d-j∈s ∧ j∈s)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (hc : Golay.complementary n a b)
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (u scalar : ZMod p) (root : u*u= -1)
    (w : support → ZMod p) (eq : equation n p a b d support u w) (h : support → Gaussian)
    (lifted : ∀ j, red p u (h j)=scalar*w j) (odd : (∑ j, red 2 1 (h j))=1)
    (sharp : (∑ j, norm (h j))=p) (r : Sample n s) :
    norm (combination (golayColumn n s support a b d r) h)=p := by
  apply equality_shell _ (golay_orthogonal n s support a b d ha hb hc cover) _ p u root h _ odd sharp r
  · intro t j; exact normalized_entries n s a b ha hb t.1 t.2 d j
  · intro t
    exact scaled_relation _ _ _ _ _ _ (normalized_dependency n s support a b d ha hb cover p hp u root w
      (zero_coefficients n p a b d support bounds u w eq) t) lifted

#print axioms polynomial_equality_shell
#print axioms zero_coefficients
#print axioms polynomial_short_lift
end QuaternaryPolynomialLift
