import PrimeOrbit
import HalfDescent

/-! The actual binary factors at length 164. All number-valued
parameters in the certificates below use kernel reduction. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
namespace BinaryFactors
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
local notation "F" => ZMod 2

private theorem full_eq (n : ℕ) : Full n = ∑ i ∈ Finset.range n, X^i := by
  unfold Full Low mask enc
  apply Finset.sum_congr rfl
  intro i h
  simp [indicator,unitRow,Finset.mem_range.mp h]

private theorem full_coeff (n i : ℕ) :
    (Full n).coeff i=if i<n then 1 else 0 := by
  simp [Full,Low,mask_coeff,unitRow]

private theorem twice (a : F[X]) : a+a=0 := by
  have h := congrArg (C : F →+* F[X]) (show (2:F)=0 by decide +kernel)
  rw [map_ofNat,map_zero] at h
  rw [←two_mul,h,zero_mul]

private theorem geom (n : ℕ) : X^n+1=(1+X)*Full n := by
  rw [add_comm,full_eq]
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,←ih,add_mul,one_mul,←add_assoc,
        add_assoc (1:F[X]) (X^n) (X^n),twice,add_zero,pow_succ']

theorem full_degree (n : ℕ) : (Full (n+1)).natDegree=n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [full_coeff,if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [full_coeff,if_pos (by omega)]
    exact one_ne_zero

theorem interval_prime {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (orbit : ∀ i : Fin d, ∀ j : Fin d, 2^i.val%p=2^j.val%p → i=j)
    (odd : p%2=1) {g : F[X]} (deg : g.natDegree=d) (div : g ∣ Full p) :
    Prime g := by
  apply PrimeOrbit.prime hp hd orbit deg
  · rw [geom]; exact dvd_mul_of_dvd_right div _
  · intro zero
    have e : eval 1 (Full p)=1 := by
      rw [full_eq,eval_finset_sum]
      simp only [eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      have e := congrArg (Nat.cast : ℕ → F) (show p=2*(p/2)+1 by omega)
      rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (2:F)=0 by decide +kernel]
      simp
    obtain ⟨r,t⟩:=div
    rw [t,eval_mul,zero,zero_mul] at e
    exact zero_ne_one e

def bitPoly (a : ℕ) : F[X] := mask F 21 (fun i => a.testBit i)
def bitVal (a i : ℕ) : F := if i<21 ∧ a.testBit i then 1 else 0
abbrev left : F[X] := bitPoly 0x17ce7d
abbrev right : F[X] := bitPoly 0x1b4e5b

theorem coeff_bit (a i : ℕ) : (bitPoly a).coeff i = bitVal a i :=
  mask_coeff _ _ _

theorem bit_le (a : ℕ) : (bitPoly a).natDegree≤20 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_bit,bitVal,if_neg (by omega)]

private theorem bit_features {a : ℕ}
    (hi : bitVal a 20≠0)
    (pal : ∀ i : Fin 21, bitVal a i.val=bitVal a (20-i.val)) :
    (bitPoly a).natDegree=20 ∧ (bitPoly a).reverse=bitPoly a := by
  have d:=(bit_le a).antisymm (le_natDegree_of_ne_zero (by rw [coeff_bit]; exact hi))
  refine ⟨d,?_⟩
  ext i
  rw [Polynomial.reverse,d,coeff_reflect,coeff_bit,coeff_bit]
  by_cases h : i≤20
  · rw [revAt_le h]
    exact (pal ⟨i,by omega⟩).symm
  · simp [revAt,h]

theorem left_features : left.natDegree=20 ∧ left.reverse=left := by
  exact bit_features (a:=0x17ce7d) (by decide +kernel) (by decide +kernel)
theorem right_features : right.natDegree=20 ∧ right.reverse=right := by
  exact bit_features (a:=0x1b4e5b) (by decide +kernel) (by decide +kernel)

private def conv (i : ℕ) : F :=
  ∑ k ∈ Finset.range (i+1), bitVal 0x17ce7d k * bitVal 0x1b4e5b (i-k)

private theorem multiply : ∀ i : Fin 41, conv i.val=1 := by decide +kernel

theorem split : left*right=Full 41 := by
  ext i
  rw [full_coeff]
  by_cases h : i<41
  · rw [if_pos h,coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map]
    simpa only [conv,left,right,coeff_bit,Function.Embedding.coeFn_mk] using
      multiply ⟨i,h⟩
  · have l := left_features.1
    have r := right_features.1
    rw [if_neg h,coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]

theorem prime_left : Prime left :=
  interval_prime (p:=41) (d:=20) (by decide +kernel) (by decide) PrimeOrbit.primitive41
    (by decide) left_features.1 (by rw [←split]; exact dvd_mul_right _ _)

theorem prime_right : Prime right :=
  interval_prime (p:=41) (d:=20) (by decide +kernel) (by decide) PrimeOrbit.primitive41
    (by decide) right_features.1 (by rw [←split]; exact dvd_mul_left _ _)

theorem prime53 : Prime (Full 53) :=
  interval_prime (p:=53) (d:=52) (by decide +kernel) (by decide) PrimeOrbit.primitive53
    (by decide) (full_degree 52) dvd_rfl

theorem prime61 : Prime (Full 61) :=
  interval_prime (p:=61) (d:=60) (by decide +kernel) (by decide) PrimeOrbit.primitive61
    (by decide) (full_degree 60) dvd_rfl

private theorem double (m : ℕ) :
    Full (m+m)=(1+X)*(Full m)^2 := by
  have a : Full (m+m)=(1+X^m)*Full m := by
    rw [full_eq,full_eq, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
    simp [pow_add]
  rw [a,add_comm (1:F[X]),geom]
  ring

theorem factors : Full 164=(1+X)^3*left^4*right^4 := by
  rw [show 164=(41+41)+(41+41) by decide,double,double,←split]
  ring

/-- Self-reciprocal factors used in the enumeration, instantiated on
the original binary rows satisfying the full aperiodic equations. -/
theorem product_orders (x y : Row) (hx : binary 164 x) (hy : binary 164 y)
    (hc : complementary 164 x y) (f : F[X]) (hf : f=left ∨ f=right) (k : ℕ) :
    f^k ∣ Low 164 (agree 164 x y) * Low 164 (agree 164 x (FromGolay.reflect 164 y)) ↔
      f^k ∣ (1+X)^3*left^4*right^4 := by
  rw [←factors]
  have two : ∀ a : F, a=0 ∨ a=1 := by decide +kernel
  rcases hf with rfl|rfl
  · apply exact_orders two (by decide) x y hx hy hc prime_left left_features.2
      (by rw [left_features.1];decide)
    rw [left,coeff_bit];decide +kernel
  · apply exact_orders two (by decide) x y hx hy hc prime_right right_features.2
      (by rw [right_features.1];decide)
    rw [right,coeff_bit];decide +kernel

#print axioms product_orders
#print axioms prime53
#print axioms prime61
end
end BinaryFactors
