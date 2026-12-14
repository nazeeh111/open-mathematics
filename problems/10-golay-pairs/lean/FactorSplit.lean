import ValuationCases

/-! From the exact orders to the two quotient polynomials in the search. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases

namespace FactorSplit
noncomputable section
local notation "F" => ZMod 2
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def block (a b u : ℕ) : F[X] := t^u * left^a * right^b

variable {p x y z : F[X]} {a b u : ℕ}

theorem nonzero (a b u : ℕ) : block a b u ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero u t_prime.ne_zero)
    (pow_ne_zero a prime_left.ne_zero)) (pow_ne_zero b prime_right.ne_zero)

theorem block_degree (a b u : ℕ) :
    (block a b u).natDegree=20*(a+b)+u := by
  have tu := pow_ne_zero u t_prime.ne_zero
  have fa := pow_ne_zero a prime_left.ne_zero
  have gb := pow_ne_zero b prime_right.ne_zero
  rw [block,natDegree_mul (mul_ne_zero tu fa) gb,natDegree_mul tu fa,
    natDegree_pow,natDegree_pow,natDegree_pow,t_degree,left_features.1,right_features.1]
  omega

theorem blocks (ha : a≤4) (hb : b≤4) (hu : u≤3) :
    block a b u * block (4-a) (4-b) (3-u)=Full 164 := by
  rw [factors,block,block]
  calc
    _ = t^(u+(3-u))*left^(a+(4-a))*right^(b+(4-b)) := by
      rw [pow_add,pow_add,pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hu]

private theorem pal_mul (hx : x≠0) (hy : y≠0) (lx : x.reverse=x)
    (ly : y.reverse=y) : (x*y).reverse=x*y := by
  rw [reverse_mul (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy)),lx,ly]

private theorem pal_pow (hx : x≠0) (lx : x.reverse=x) (m : ℕ) :
    (x^m).reverse=x^m := by
  induction m with
  | zero => simp [Polynomial.reverse]
  | succ m ih =>
    rw [pow_succ]
    exact pal_mul (pow_ne_zero _ hx) hx ih lx

theorem palindrome (a b u : ℕ) : (block a b u).reverse=block a b u := by
  apply pal_mul (mul_ne_zero (pow_ne_zero u t_prime.ne_zero)
    (pow_ne_zero a prime_left.ne_zero)) (pow_ne_zero b prime_right.ne_zero)
  · exact pal_mul (pow_ne_zero _ t_prime.ne_zero) (pow_ne_zero _ prime_left.ne_zero)
      (pal_pow t_prime.ne_zero t_pal _) (pal_pow prime_left.ne_zero left_features.2 _)
  · exact pal_pow prime_right.ne_zero right_features.2 _

private theorem separate (hp : Prime p) (hx : Prime x) (neq : p ≠ x) : ¬p ∣ x := by
  intro h
  obtain ⟨g,hg⟩ := h
  have un := (hx.irreducible.isUnit_or_isUnit hg).resolve_left hp.not_unit
  obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp un
  have opts : ∀ v : F, v=0 ∨ v=1 := by decide +kernel
  have q := (opts r).resolve_left hr.ne_zero
  rw [q,map_one,mul_one] at hg
  exact neq hg.symm

theorem divides (dt : t^u ∣ x) (dl : left^a ∣ x) (dr : right^b ∣ x) : block a b u ∣ x := by
  have tl := separate prime_left t_prime (by
    intro h
    have eq := t_degree
    rw [←h,left_features.1] at eq
    contradiction)
  have tr := separate prime_right t_prime (by
    intro h
    have eq := t_degree
    rw [←h,right_features.1] at eq
    contradiction)
  have lr := separate prime_right prime_left (by
    intro h
    have eq := congrArg (fun a : F[X] => a.coeff 1) h
    simp only [left,right,coeff_bit] at eq
    exact (by decide +kernel : bitVal 0x1b4e5b 1 ≠ bitVal 0x17ce7d 1) eq)
  obtain ⟨v,rfl⟩ := dt
  obtain ⟨q,rfl⟩ := prime_left.pow_dvd_of_dvd_mul_left a
    (fun eq => tl (prime_left.dvd_of_dvd_pow eq)) dl
  have dq := prime_right.pow_dvd_of_dvd_mul_left b
    (fun eq => lr (prime_right.dvd_of_dvd_pow eq))
    (prime_right.pow_dvd_of_dvd_mul_left b (fun eq => tr (prime_right.dvd_of_dvd_pow eq)) dr)
  obtain ⟨l,rfl⟩ := dq
  exact ⟨l,by unfold block; ring⟩

theorem no_more (h : Order p x u) (d : p^u ∣ y) (e : x=y*z) : ¬p ∣ z := by
  intro k
  apply h.2
  rw [e,pow_succ]
  exact mul_dvd_mul d k

theorem shape (ord : Order t x u) (ol : Order left x a) (orr : Order right x b)
    {h : F[X]} (eq : x=block a b u*h) :
    eval 1 h=1 ∧ ¬left ∣ h ∧ ¬right ∣ h := by
  have low : ¬t ∣ h := no_more ord
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) eq
  have high : ¬left ∣ h := no_more ol
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) eq
  have other : ¬right ∣ h := no_more orr (dvd_mul_left _ _) eq
  refine ⟨?_,high,other⟩
  have opts : ∀ v : F, v=0 ∨ v=1 := by decide +kernel
  apply (opts _).resolve_left
  intro z
  apply low
  rw [t_eq]
  exact dvd_iff_isRoot.mpr z

structure Quotient (q h : F[X]) : Prop where
  degree : h.natDegree < q.natDegree
  mirror : h+Polynomial.reflect q.natDegree h=q
  endpoint : h.coeff 0=1
  odd : eval 1 h=1
  first : ¬left ∣ h
  second : ¬right ∣ h

theorem extract {q h : F[X]} (ord : Order t x u) (ol : Order left x a)
    (orr : Order right x b) (eq : x=block a b u*h) (nq : q≠0)
    (prod : block a b u*q=Full 164) (start : x.coeff 0=1)
    (size : x.natDegree<163) (pal : x+Polynomial.reflect 163 x=Full 164) :
    Quotient q h := by
  have np := nonzero a b u
  have nh : h≠0 := by intro he; simp [eq,he] at start
  have dim := congrArg natDegree prod
  rw [natDegree_mul np nq,full_degree 163] at dim
  rw [eq,natDegree_mul np nh] at size
  have d : h.natDegree < q.natDegree := by omega
  obtain ⟨one,first,second⟩ := shape ord ol orr eq
  refine ⟨d,?_,?_,one,first,second⟩
  · have pr : Polynomial.reflect (block a b u).natDegree (block a b u)=block a b u :=
      palindrome a b u
    rw [eq,←dim,reflect_mul _ _ le_rfl d.le,pr,←mul_add,←prod] at pal
    exact mul_left_cancel₀ np pal
  · rw [eq,mul_coeff_zero] at start
    have opts : ∀ v : F, v=0 ∨ v=1 := by decide +kernel
    exact (opts _).resolve_left (by intro zero; simp [zero] at start)

theorem quotient_product {h k v : F[X]} (e : x=p*h) (f : y=z*k) (d : p*z=Full 164)
    (norm : x*y=Full 164*v) : h*k=v := by
  have nz : Full 164 ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0<(Full 164).natDegree by rw [full_degree 163]; decide)
  apply mul_left_cancel₀ nz
  rw [←norm,e,f,←d]
  ring

#print axioms extract
#print axioms divides
#print axioms quotient_product
end
end FactorSplit
