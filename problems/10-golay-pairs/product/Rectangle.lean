import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! Ordinary polynomial products over a binary rectangle. The outer
variable indexes the even side. The argument reduces the other variable
at prime divisors of its interval polynomial, avoiding splitting fields. -/
namespace OddRectangle
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000
local notation "F" => ZMod 2
abbrev R := Polynomial (ZMod 2)
abbrev Box := Polynomial R

private theorem twice {K : Type*} [Ring K] (h : (2:K)=0) (x : K) : x+x=0 := by
  rw [← two_mul,h,zero_mul]

theorem two : (2:F)=0 := by decide +kernel
theorem twoR : (2:R)=0 := by
  have e := congrArg (C : F →+* R) two
  rw [map_ofNat,map_zero] at e
  exact e

theorem twoB : (2:Box)=0 := by
  have e := congrArg (C : R →+* Box) twoR
  rw [map_ofNat,map_zero] at e
  exact e

/-- A pair with product one monomial must consist of monomials. -/
theorem one_term {K : Type*} [CommRing K] [IsDomain K] (a : K) (ha : a ≠ 0)
    (n : ℕ) (s t : K[X]) (h : s*t = C a * X^n) :
    ∃ i j : ℕ, i+j=n ∧ s=C (s.eval 1)*X^i ∧ t=C (t.eval 1)*X^j := by
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,mul_one] at h
    have nz : s*t≠0 := by rw [h]; exact C_ne_zero.mpr ha
    have e := congrArg natDegree h
    rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
      natDegree_C] at e
    refine ⟨0,0,rfl,?_,?_⟩
    · have eq := eq_C_of_natDegree_eq_zero (show s.natDegree=0 by omega)
      rw [eq, eval_C,pow_zero,mul_one]
    · have eq := eq_C_of_natDegree_eq_zero (show t.natDegree=0 by omega)
      rw [eq, eval_C,pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at h
    have div : X ∣ s*t := h.symm ▸ (dvd_mul_left _ _)
    rcases prime_X.dvd_or_dvd div with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · rw [mul_assoc, mul_comm (C a * X^n)] at h
      obtain ⟨i,j,d,hs,ht⟩ := ih w t (mul_left_cancel₀ X_ne_zero h)
      refine ⟨i+1,j,by omega,?_,ht⟩
      rw [eval_mul,eval_X,one_mul,pow_succ,← mul_assoc,← hs,mul_comm]
    · rw [← mul_assoc, mul_comm s X,mul_assoc, mul_comm (C a * X^n)] at h
      obtain ⟨i,j,d,hs,ht⟩ := ih s w (mul_left_cancel₀ X_ne_zero h)
      refine ⟨i,j+1,by omega,hs,?_⟩
      rw [eval_mul,eval_X,one_mul,pow_succ,← mul_assoc,← ht,mul_comm]

def interval (d : ℕ) : R := ∑ i ∈ Finset.range d, X^i

theorem coeff_interval (d i : ℕ) : (interval d).coeff i = if i<d then 1 else 0 := by
  simp [interval,finset_sum_coeff, coeff_X_pow]

theorem interval_ne (d : ℕ) : interval (d+1) ≠ 0 := by
  intro h
  have e := coeff_interval (d+1) 0
  simp [h] at e

theorem interval_degree (d : ℕ) : (interval (d+1)).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_interval,if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [coeff_interval,if_pos (by omega)]
    exact one_ne_zero

theorem geometric (d : ℕ) : (1+X)*interval d = 1+X^d := by
  induction d with
  | zero => simp [interval,twice twoR]
  | succ d ih =>
    have e : interval (d+1)=interval d+X^d := Finset.sum_range_succ _ _
    rw [e,mul_add,ih,add_mul,one_mul,← add_assoc,add_assoc (1:R),
       twice twoR,add_zero,pow_succ']

theorem odd (c : ℕ) : ((↑(2*c+1):F))=1 := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,Nat.cast_one,zero_add]

/-- No prime square divides the odd interval. -/
theorem simple (c : ℕ) (p : R) (prime : Prime p) (h : p^2 ∣ interval (2*c+1)) :
    False := by
  have a : p^2 ∣ 1+X^(2*c+1) := by
    rw [← geometric]; exact dvd_mul_of_dvd_right h _
  have b : p ∣ derivative (1+X^(2*c+1)) := by
    obtain ⟨q,hq⟩ := a
    rw [hq,derivative_mul,derivative_pow]
    exact dvd_add (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _) _)
      (dvd_mul_of_dvd_left (by rw [sq]; exact dvd_mul_right _ _) _)
  rw [map_add,derivative_one,zero_add,derivative_X_pow,odd c,map_one,one_mul] at b
  have d := dvd_trans (show p ∣ p^2 by rw [sq]; exact dvd_mul_right _ _) a
  have one : p ∣ (1:R) := by
    have r := dvd_mul_of_dvd_left b (X:R)
    rw [show 2*c+1-1=2*c by omega,←pow_succ] at r
    simpa using dvd_sub d r
  exact prime.not_unit (isUnit_iff_dvd_one.mpr one)

private theorem prime_degree (p : R) (h : Prime p) : 0<p.natDegree := by
  by_contra! l
  apply h.not_unit
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree h.ne_zero,
    show p.natDegree=0 by omega]
  rfl

private theorem radical (a z : R) (nz : a≠0)
    (simplicity : ∀ p : R, Prime p → p^2 ∣ a → False)
    (all : ∀ p : R, Prime p → p ∣ a → p ∣ z) : a ∣ z := by
  by_cases hu : IsUnit a
  · exact hu.dvd
  obtain ⟨p,hi,hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu nz
  have pr := hi.prime
  obtain ⟨b,rfl⟩ := hpa
  have hb := right_ne_zero_of_mul nz
  have lt := prime_degree p pr
  have dp : p ∣ z := all p pr (dvd_mul_right p b)
  obtain ⟨q,rfl⟩ := dp
  apply mul_dvd_mul_left
  refine radical b q hb (fun r e d => simplicity r e (dvd_mul_of_dvd_right d p)) ?_
  intro r e d
  rcases e.dvd_or_dvd (all r e (dvd_mul_of_dvd_right d _)) with f|f
  · exact False.elim (simplicity r e (by rw [sq]; exact mul_dvd_mul f d))
  · exact f
termination_by a.natDegree
decreasing_by subst a; rw [natDegree_mul pr.ne_zero hb]; omega

private theorem substitute {K : Type*} [CommRing K] (f : R →+* K) (s : Box) :
    eval 1 (s.map f) = f (eval 1 s) := by
  rw [eval_map,←eval₂_at_apply,map_one]

/-- Reduction in the first axis collapses each mask to one term in
the second axis. The exponents add to the top exponent. -/
theorem fibres {K : Type*} [CommRing K] [IsDomain K] (f : R →+* K)
    {c q : ℕ} (root : f (interval (2*c+1))=0)
    {s t w : Box} (s1 : eval 1 s=X^c) (t1 : eval 1 t=X^c)
    (pair : s*t=C (interval (2*c+1))*w+C (X^(2*c):R)*X^q) :
    ∃ i j : ℕ, i+j=q ∧ s.map f=C (f (X^c))*X^i ∧ t.map f=C (f (X^c))*X^j := by
  have nonzero : f X≠0 := by
    intro e
    have a := congrArg f (geometric (2*c+1))
    simp [root,e] at a
  have hx : f (X^(2*c))≠0 := by rw [map_pow]; exact pow_ne_zero _ nonzero
  have rel := congrArg (fun v : Box => v.map f) pair
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,root,map_zero,zero_mul,zero_add] at rel
  have a := one_term _ hx q _ _ rel
  rw [substitute,substitute,s1,t1] at a
  exact a

theorem reverse_mod_interval {c q : ℕ} {s t w : Box}
    (s1 : eval 1 s=X^c) (t1 : eval 1 t=X^c)
    (pair : s*t=C (interval (2*c+1))*w+C (X^(2*c):R)*X^q)
    (l : ℕ) (hl : l≤q) :
    interval (2*c+1) ∣ s.coeff (q-l)+t.coeff l := by
  apply radical _ _ (interval_ne _) (simple c)
  intro p prime div
  let I : Ideal R := Ideal.span {p}
  have inst : I.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  let f := Ideal.Quotient.mk I
  have test (x : R) : f x=0 ↔ p ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [←test,map_add,←coeff_map,←coeff_map]
  obtain ⟨i,j,b,es,et⟩ := fibres f ((test _).mpr div) s1 t1 pair
  rw [es,et,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases e : l=j
  · rw [if_pos (show q-l=i by omega),if_pos e,←map_add,twice twoR,map_zero]
  · rw [if_neg (show ¬ q-l=i by omega),if_neg e,add_zero]

theorem multiple {a : R} {c : ℕ} (degree : a.natDegree ≤ 2*c)
    (div : interval (2*c+1) ∣ a) :
    a=0 ∨ a=interval (2*c+1) := by
  by_cases za : a=0
  · exact .inl za
  right
  obtain ⟨b,rfl⟩ := div
  rw [natDegree_mul (interval_ne _) (right_ne_zero_of_mul za),interval_degree] at degree
  have e := eq_C_of_natDegree_eq_zero (show b.natDegree=0 by omega)
  have bit : ∀ v : F, v=0 ∨ v=1 := by decide +kernel
  rcases bit (b.coeff 0) with z|z
  · exfalso
    exact za (by rw [e,z,map_zero,mul_zero])
  · rw [e,z,map_one,mul_one]

def rise (k : R) : Box := k.map C

def atOne (s : Box) : R := s.map (evalRingHom 1)

theorem interval_one (c : ℕ) : eval 1 (interval (2*c+1)) = 1 := by
  unfold interval
  rw [eval_finset_sum]
  simp only [eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact odd c

theorem offset {s t w : Box} {c q : ℕ} (s1 : eval 1 s=X^c) (t1 : eval 1 t=X^c)
    (pair : s*t=C (interval (2*c+1))*w+C (X^(2*c):R)*X^q)
    (mirror : ∀ l, l≤q → s.coeff (q-l) + reflect (2*c) (s.coeff l) = interval (2*c+1))
    (ds : ∀ l, (s.coeff l).natDegree ≤ 2*c) (dt : ∀ l, (t.coeff l).natDegree ≤ 2*c)
    (hs : s.natDegree≤q) (ht : t.natDegree≤q)
    {sx : Box} (rs : ∀ l, sx.coeff l = reflect (2*c) (s.coeff l)) :
    t+sx=C (interval (2*c+1))*rise (atOne (t+sx)) := by
  ext l : 1
  rw [coeff_C_mul,rise,coeff_map,atOne,coeff_map, coeff_add,rs]
  have result : t.coeff l + reflect (2*c) (s.coeff l)=0 ∨
      t.coeff l + reflect (2*c) (s.coeff l)=interval (2*c+1) := by
    by_cases h : l≤q
    · apply multiple
      · apply (natDegree_add_le _ _).trans
        refine max_le (dt l) ?_
        rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [coeff_reflect,show revAt (2*c) i=i by simp [revAt,not_le_of_gt hi]]
        exact coeff_eq_zero_of_natDegree_lt ((ds _).trans_lt hi)
      · have g := reverse_mod_interval s1 t1 pair l h
        have r := dvd_add g (show interval (2*c+1) ∣ s.coeff (q-l)+reflect (2*c) (s.coeff l)
          by rw [mirror l h])
        rw [show ∀ a b d : R, a+b+(a+d)=a+a+(b+d) from fun a b d => by ring,
          twice twoR,zero_add] at r
        exact r
    · left
      rw [coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by omega : q<l)),
          coeff_eq_zero_of_natDegree_lt (ht.trans_lt (by omega : q<l)),zero_add]
      ext i
      rw [coeff_reflect,coeff_zero,coeff_zero]
  rcases result with e | e
  · rw [e,map_zero,map_zero,mul_zero]
  · rw [e,coe_evalRingHom,interval_one,map_one,mul_one]

theorem eval_product {s t w : Box} {c q : ℕ}
    (pair : s*t=C (interval (2*c+1))*w+C (X^(2*c):R)*X^q)
    (ev : eval 1 w=0)
    (pal : (eval 1 s).coeff ((eval 1 s).natDegree)=
        (eval 1 s).coeff (2*c-(eval 1 s).natDegree)) :
    eval 1 s=X^c ∧ eval 1 t=X^c := by
  have r:=congrArg (eval 1) pair
  simp only [eval_mul,eval_add,ev,mul_zero,zero_add,eval_C,eval_pow,eval_X,one_pow,mul_one] at r
  obtain ⟨i,j,b,f,g⟩ := one_term (1:F) one_ne_zero (2*c) (eval 1 s) (eval 1 t) (by rw [map_one,one_mul]; exact r)
  have two_elem : ∀ v : F, v=0 ∨ v=1 := by decide +kernel
  have ns := left_ne_zero_of_mul (show eval 1 s * eval 1 t ≠ 0 by
    rw [r]; exact pow_ne_zero _ X_ne_zero)
  have nt := right_ne_zero_of_mul (show eval 1 s * eval 1 t ≠ 0 by
    rw [r]; exact pow_ne_zero _ X_ne_zero)
  have fs : eval 1 s=X^i := by
    rcases two_elem (eval 1 (eval 1 s)) with l|l
    · rw [l,map_zero,zero_mul] at f; contradiction
    · rwa [l,map_one,one_mul] at f
  have ft : eval 1 t=X^j := by
    rcases two_elem (eval 1 (eval 1 t)) with l|l
    · rw [l,map_zero,zero_mul] at g; contradiction
    · rwa [l,map_one,one_mul] at g
  rw [fs,natDegree_X_pow,coeff_X_pow,coeff_X_pow,if_pos rfl] at pal
  have he : 2*c-i=i := by
    by_contra e
    rw [if_neg e] at pal
    exact one_ne_zero pal
  rw [show i=c by omega] at fs
  rw [show j=c by omega] at ft
  exact ⟨fs,ft⟩

/-- The derivative contradiction at the second coordinate, without a
splitting field. A square plus an odd monomial cannot contain the square
of a nonconstant interval with constant coefficient one. -/
theorem double_root (a b : R) (r : ℕ) (hr : 1<r)
    (rel : a*a=(interval r)^2*b + X^(2*r-1)) : False := by
  have u : interval r ∣ derivative (X^(2*r-1) : R) := by
    have e := congrArg derivative rel
    rw [derivative_mul,mul_comm (derivative a),twice twoR,map_add,derivative_mul,
        derivative_pow,show ((2:ℕ):F)=0 by decide +kernel,map_zero,
        zero_mul,zero_mul,zero_mul,zero_add] at e
    have d : interval r ∣ (interval r)^2 * derivative b :=
      dvd_mul_of_dvd_left (by rw [sq]; exact dvd_mul_right _ _) _
    have z : interval r ∣ (interval r)^2 * derivative b + derivative (X^(2*r-1) : R) :=
      e ▸ dvd_zero _
    exact (dvd_add_right d).mp z
  have eq : 2*r-1=2*(r-1)+1 := by omega
  rw [derivative_X_pow,eq,odd (r-1),map_one,one_mul] at u
  obtain ⟨i,_,assoc⟩ := (dvd_prime_pow prime_X _).mp u
  obtain ⟨e,he⟩ := assoc.symm
  obtain ⟨z,_,hz⟩ := (Polynomial.isUnit_iff.mp (Units.isUnit e))
  rw [←hz,mul_comm] at he
  have t := congrArg (fun u : R => u.coeff 0) he
  simp only [coeff_C_mul_X_pow, coeff_interval, if_pos (show 0<r by omega)] at t
  have l : i=0 := by
    by_contra k
    rw [if_neg (by omega : ¬0=i)] at t
    exact zero_ne_one t
  rw [l,pow_zero,mul_one] at he
  have m := congrArg natDegree he
  rw [natDegree_C,show r=r-1+1 by omega,interval_degree] at m
  omega

end
end OddRectangle
