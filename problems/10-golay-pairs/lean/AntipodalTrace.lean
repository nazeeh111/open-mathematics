import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AntipodalTrace

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute binary trace, written in the ambient field as the sum of
the d Frobenius conjugates for |K|=2^d. -/
def binaryTrace (d : ℕ) (a : K) : K := ∑ i ∈ Finset.range d, a^(2^i)

omit [CharP K 2] in
private theorem card_power [Fintype K] (a : K) : a ^ Fintype.card K = a := by
  classical
  by_cases h:a=0
  · subst a; exact zero_pow Fintype.card_ne_zero
  have unitpow:=pow_card_eq_one (x:=Units.mk0 a h)
  have hp : a^(Fintype.card K - 1)=1 := by
    simpa only [Fintype.card_units,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one]
      using congrArg Units.val unitpow
  rw [← Nat.succ_pred_eq_of_pos Fintype.card_pos,pow_succ,Nat.pred_eq_sub_one,hp,one_mul]

/-- Artin–Schreier telescoping over an arbitrary characteristic-two field. -/
theorem trace_difference (d : ℕ) (y : K) :
    binaryTrace d (y^2+y)=y^(2^d)+y := by
  induction d with
  | zero => simp [binaryTrace,CharTwo.add_self_eq_zero]
  | succ d ih =>
    rw [binaryTrace,Finset.sum_range_succ,←binaryTrace,ih,add_pow_char_pow,
      ←pow_mul,show 2*2^d=2^(d+1) by rw [pow_succ,Nat.mul_comm]]
    calc
      _=(y^(2^d)+y^(2^d))+(y^(2^(d+1))+y) := by ac_rfl
      _=_ := by rw [CharTwo.add_self_eq_zero,zero_add]

/-- The explicit Artin–Schreier witness for a nonzero inverse sum. -/
theorem inverse_sum_preimage (x C : K) (hx : x≠0) (hC : C≠0) (h : x+x⁻¹=C) :
    ((x+1)⁻¹)^2+(x+1)⁻¹=C⁻¹ := by
  have h1 : x+1≠0 := by
    intro hz
    have hx1 : x=1 := by
      calc
        x=(x+1)+1 := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
        _=1 := by rw [hz,zero_add]
    subst x
    apply hC
    rw [←h,inv_one,CharTwo.add_self_eq_zero]
  have hc : C*x=x^2+1 := by rw [←h,add_mul,inv_mul_cancel₀ hx,pow_two]
  apply (mul_left_inj' hC).mp
  rw [inv_mul_cancel₀ hC]
  field_simp [h1]
  have sq : (x+1)^2=x^2+1 := by simpa using add_pow_char x (1:K) 2
  rw [sq]
  have aux : x+1+(x^2+1)=x*(x+1) := by
    calc
      _=(x^2+x)+(1+1) := by ac_rfl
      _=_ := by rw [CharTwo.add_self_eq_zero,add_zero]; ring
  rw [aux,←hc]; ring

/-- In a finite field of size 2^d, every nonzero C of the form x+x⁻¹
has absolute trace Tr(1/C)=0. -/
theorem trace_inverse_sum [Fintype K] (d : ℕ) (card : Fintype.card K=2^d)
    (x C : K) (hx : x≠0) (hC : C≠0) (h : x+x⁻¹=C) :
    binaryTrace d C⁻¹=0 := by
  rw [←inverse_sum_preimage x C hx hC h,trace_difference,←card,card_power,
    CharTwo.add_self_eq_zero]

#print axioms trace_inverse_sum

omit [CharP K 2] in
/-- The quadratic with roots a and its inverse has no third root. -/
theorem inverse_sum_roots (x a : K) (hx : x≠0) (ha : a≠0)
    (h : x+x⁻¹=a+a⁻¹) : x=a ∨ x=a⁻¹ := by
  have eq : x^2+1=(a+a⁻¹)*x := by rw [←h,add_mul,inv_mul_cancel₀ hx,pow_two]
  have zero : (x-a)*(x-a⁻¹)=0 := by
    calc
      _=(x^2+a*a⁻¹)-(a+a⁻¹)*x := by ring
      _=0 := by rw [mul_inv_cancel₀ ha,eq,sub_self]
  simpa only [sub_eq_zero] using mul_eq_zero.mp zero

omit [CharP K 2] in
/-- A fixed Frobenius value cannot have the inverse sum of two
distinct values exchanged by that Frobenius power. -/
theorem swapped_roots (q : ℕ) (x a : K) (hx : x≠0) (ha : a≠0)
    (fixed : x^q=x) (swapped : a^q=a⁻¹) (different : a≠a⁻¹) :
    x+x⁻¹≠a+a⁻¹ := by
  intro h
  rcases inverse_sum_roots x a hx ha h with eq|eq
  · rw [eq,swapped] at fixed
    exact different fixed.symm
  · rw [eq,inv_pow,swapped,inv_inv] at fixed
    exact different fixed

/-- Evaluation at z of an inversion-symmetric binary Laurent mask.
The support lists one exponent from each reflected pair. -/
def symmetricValue (center : Bool) (support : Finset ℕ) (z : K) : K :=
  (if center then 1 else 0) + ∑ j ∈ support, (z^j+(z^j)⁻¹)

theorem symmetric_fixed (k : ℕ) (z : K) (action : z^(2^k)=z⁻¹)
    (center : Bool) (support : Finset ℕ) :
    (symmetricValue center support z)^(2^k)=symmetricValue center support z := by
  have swapped (j : ℕ) : (z^j)^(2^k)=(z^j)⁻¹ := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,action,inv_pow]
  unfold symmetricValue
  rw [add_pow_char_pow,sum_pow_char_pow]
  have c : ((if center then 1 else 0):K)^(2^k)=(if center then 1 else 0) := by
    cases center <;> simp
  rw [c]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [add_pow_char_pow,inv_pow,swapped,inv_inv,add_comm]

/-- At a primitive odd-order root, a two-site reflected mismatch is
impossible when a power of two is minus one modulo the root order.
A second normalized folded selector inverse to x gives the left side. -/
theorem two_site_obstruction (m k j : ℕ) (hm : Odd m)
    (lo : 0<j) (hi : j<m) (exponent : m ∣ 2^k+1) (z : K)
    (hz : z≠0) (ord : orderOf z=m) (center : Bool) (support : Finset ℕ)
    (unit : symmetricValue center support z≠0) :
    let x:=symmetricValue center support z
    x+x⁻¹≠z^j+(z^j)⁻¹ := by
  have pow_one : z^(2^k+1)=1 := (orderOf_dvd_iff_pow_eq_one.mp (ord ▸ exponent))
  have action : z^(2^k)=z⁻¹ := by
    rw [pow_succ] at pow_one
    exact (mul_left_inj' hz).mp (by simpa [inv_mul_cancel₀ hz] using pow_one)
  apply swapped_roots (2^k) _ _ unit (pow_ne_zero _ hz) (symmetric_fixed k z action center support)
  · rw [←pow_mul,Nat.mul_comm,pow_mul,action,inv_pow]
  · intro h
    have eq:z^(2*j)=1 := by
      rw [Nat.mul_comm,pow_mul,pow_two]
      nth_rw 1 [h]
      exact inv_mul_cancel₀ (pow_ne_zero _ hz)
    have div : m ∣ 2*j := ord ▸ orderOf_dvd_of_pow_eq_one eq
    exact (Nat.not_dvd_of_pos_of_lt lo hi) (hm.coprime_two_right.dvd_of_dvd_mul_left div)

#print axioms two_site_obstruction

private noncomputable def trPoly (K : Type*) [Field K] : ℕ → Polynomial K
  | 0=>0
  | d+1=>Polynomial.X^(2^d)+trPoly K d

omit [CharP K 2] in
private theorem tr_eval (a : K) (d : ℕ) : (trPoly K d).eval a=binaryTrace d a := by
  induction d with
  | zero => simp [trPoly,binaryTrace]
  | succ d ih => simp [trPoly,binaryTrace,Finset.sum_range_succ,ih,add_comm]

omit [CharP K 2] in
private theorem tr_degree (d : ℕ) : (trPoly K (d+1)).natDegree=2^d := by
  induction d with
  | zero => simp [trPoly]
  | succ d ih =>
    change (Polynomial.X^(2^(d+1))+trPoly K (d+1)).natDegree=_
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow,ih,pow_succ]
    have:=Nat.two_pow_pos d; omega

private theorem image_eq_trace_kernel [Fintype K] (d : ℕ) (size : Fintype.card K=2^(d+1)) :
    ∀ a : K, binaryTrace (d+1) a=0 ↔ ∃ y : K, y^2+y=a := by
  classical
  let f:=fun y : K => y^2+y
  let image:=Finset.univ.image f
  let kernel:=Finset.univ.filter (fun a : K=>binaryTrace (d+1) a=0)
  have incl : image ⊆ kernel := by
    intro y hy
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by
      change binaryTrace (d+1) (w^2+w)=0
      rw [trace_difference,←size,card_power,CharTwo.add_self_eq_zero]⟩
  have upper : kernel.card≤2^d := by
    rw [←tr_degree (K:=K) d]
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    have z:binaryTrace (d+1) a=0 := (Finset.mem_filter.mp ha).2
    apply (Polynomial.mem_roots _).mpr
    · simpa [Polynomial.IsRoot,tr_eval] using z
    · intro eq
      have v:=tr_degree (K:=K) d
      rw [eq,Polynomial.natDegree_zero] at v
      exact Nat.ne_of_gt (Nat.two_pow_pos d) v.symm
  have fiber (b : K) : (Finset.univ.filter (fun y : K=> f y=b)).card≤2 := by
    let p : Polynomial K:=Polynomial.X^2+Polynomial.X-Polynomial.C b
    have deg : p.natDegree=2 := by
      have deg1 : ((Polynomial.X : Polynomial K)^2+Polynomial.X).natDegree=2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
      unfold p
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,deg1]
      simp [deg1]
    rw [←deg]
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    have eq:= (Finset.mem_filter.mp ha).2
    apply (Polynomial.mem_roots _).mpr
    · simpa [Polynomial.IsRoot,p,f,sub_eq_zero] using eq
    · intro h
      rw [h,Polynomial.natDegree_zero] at deg
      contradiction
  have count:=Finset.card_eq_sum_card_image f Finset.univ
  have lower : 2^(d+1) ≤ image.card*2 := by
    rw [←size,←Finset.card_univ,count]
    calc
      _≤∑ _b ∈ image, 2 := Finset.sum_le_sum (fun b _=>fiber b)
      _=_ := by simp
  have same : image=kernel := Finset.eq_of_subset_of_card_le incl (by rw [pow_succ] at lower; omega)
  intro a
  have eq : a∈kernel ↔ a∈image := by rw [same]
  simpa [kernel,image,f] using eq

/-- The trace condition is also sufficient over a finite field of the
stated cardinality. The field contains an inverse-sum root exactly when
the computed binary trace vanishes. -/
theorem trace_iff_inverse_sum [Fintype K] (d : ℕ) (size : Fintype.card K=2^d)
    (C : K) (nonzero : C≠0) :
    binaryTrace d C⁻¹=0 ↔ ∃ x : K, x≠0 ∧ x+x⁻¹=C := by
  constructor
  · intro h
    cases d with
    | zero => have := Fintype.one_lt_card (α:=K); simp_all
    | succ d =>
      obtain ⟨y,eq⟩:=(image_eq_trace_kernel d size C⁻¹).mp h
      have hy : y≠0 := by intro z; simp [z] at eq; exact nonzero eq.symm
      have hp : y+1≠0 := by
        intro hz
        have h0 : y^2+y=0 := by rw [show y^2+y=y*(y+1) by ring,hz,mul_zero]
        rw [h0] at eq
        exact inv_ne_zero nonzero eq.symm
      refine ⟨(y+1)/y,div_ne_zero hp hy,?_⟩
      rw [←inv_inv C,←eq,show y^2+y=y*(y+1) by ring,inv_div]
      field_simp [hy,hp]
      have sq : (y+1)^2=y^2+1 := by simpa using add_pow_char y (1:K) 2
      rw [←pow_two,←pow_two,sq]
      calc
        _=(y^2+y^2)+1 := by ac_rfl
        _=_ := by rw [CharTwo.add_self_eq_zero,zero_add]
  · rintro ⟨x,hx,h⟩
    exact trace_inverse_sum d size x C hx nonzero h

#print axioms trace_iff_inverse_sum
end AntipodalTrace
