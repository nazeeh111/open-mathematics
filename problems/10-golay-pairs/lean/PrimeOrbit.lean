import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! A Frobenius orbit in a prime quotient, including the degree bound
for a binary polynomial having a nontrivial p-th root as a zero. -/
namespace PrimeOrbit
open Polynomial
set_option maxHeartbeats 1800000
noncomputable section
local notation "F" => ZMod 2
abbrev R := Polynomial (ZMod 2)

theorem sq_eval {K : Type*} [CommRing K] (f : F →+* K)
    (g : R) (z : K) :
    eval (z^2) (g.map f)=(eval z (g.map f))^2 := by
  have two := congrArg f (show (2:F)=0 by decide +kernel)
  rw [map_ofNat,map_zero] at two
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add,eval_add,eval_add,ha,hb,add_sq,two,zero_mul,zero_mul,add_zero]
  | monomial n a =>
    have bit : ∀ x : F, x=0 ∨ x=1 := by decide +kernel
    rw [Polynomial.map_monomial,eval_monomial,eval_monomial,mul_pow,
        ←pow_mul,←pow_mul,mul_comm 2 n]
    rcases bit a with e|e <;> simp [e]

theorem root_count {K : Type*} [CommRing K] [IsDomain K] (f : F →+* K)
    {p d : ℕ} (hp : p.Prime)
    (orbit : ∀ i : Fin d, ∀ j : Fin d, 2^i.val%p=2^j.val%p → i=j)
    {g : R} (hg : g≠0) (z : K) (h : eval z (g.map f)=0)
    (nz : z≠1) (period : z^p=1) : d≤g.natDegree := by
  classical
  have ord:=orderOf_dvd_of_pow_eq_one period
  have ex : orderOf z=p := by
    rcases (Nat.dvd_prime hp).mp ord with a|a
    · exact (nz (orderOf_eq_one_iff.mp a)).elim
    · exact a
  have res (i : ℕ) : eval (z^(2^i)) (g.map f)=0 := by
    induction i with
    | zero => simpa using h
    | succ i ih => rw [pow_succ, pow_mul,sq_eval,ih];simp
  have inj (i j : ℕ) (a : i<d) (b : j<d) (e : z^(2^i)=z^(2^j)) : i=j := by
    have cmp (r s : ℕ) (lt : r<s) (l : s<p) (u : z^r=z^s) : False := by
      have positive : z≠0 := by
        intro k
        rw [k,zero_pow hp.ne_zero] at period
        exact zero_ne_one period
      have q : z^(s-r)=1 := by
        apply mul_left_cancel₀ (pow_ne_zero r positive)
        rw [←pow_add,Nat.add_sub_of_le lt.le,mul_one,u]
      have div:=orderOf_dvd_of_pow_eq_one q
      rw [ex] at div
      have := Nat.le_of_dvd (show 0<s-r by omega) div
      omega
    have e' : z^(2^i%p)=z^(2^j%p) := by
      rw [←ex,pow_mod_orderOf,pow_mod_orderOf,e]
    have ne : 2^i%p=2^j%p := by
      rcases lt_trichotomy (2^i%p) (2^j%p) with h|h|h
      · exact (cmp _ _ h (Nat.mod_lt _ hp.pos) e').elim
      · exact h
      · exact (cmp _ _ h (Nat.mod_lt _ hp.pos) e'.symm).elim
    exact congrArg Fin.val (orbit ⟨i,a⟩ ⟨j,b⟩ ne)
  have bound : (Finset.range d).card≤(g.map f).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => z^(2^i))
    · intro i _
      rw [Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hg)]
      exact res _
    · intro i hi j hj e
      exact inj _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  rw [Finset.card_range] at bound
  have a:=bound.trans (Multiset.toFinset_card_le _)
  have b:=a.trans (card_roots' _)
  rwa [natDegree_map] at b

theorem lower_degree {p d : ℕ} (hp : p.Prime)
    (orbit : ∀ i : Fin d, ∀ j : Fin d, 2^i.val%p=2^j.val%p → i=j)
    {g : R} (hg : Prime g) (div : g ∣ X^p+1) (one : eval 1 g≠0) :
    d≤g.natDegree := by
  let I : Ideal R := Ideal.span {g}
  have inst : I.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  let f:=Ideal.Quotient.mk I
  let c:=f.comp (C : F →+* R)
  have test (x : R) : f x=0 ↔ g ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have ev (a : R) : eval (f X) (a.map c) = f a := by
    rw [eval_map]
    induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [eval₂_add,ha,hb,map_add]
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow]
      rfl
  have ne : f X≠1 := by
    intro e
    have h:=ev g
    rw [e,(test _).mpr dvd_rfl] at h
    have e' : c (eval 1 g)=0 := by rw [←eval₂_at_apply,map_one,←eval_map];exact h
    exact one ((map_eq_zero_iff c c.injective).mp e')
  have per := (test _).mpr div
  rw [map_add,map_pow,map_one] at per
  have eq := congrArg c (show (1:F)+1=0 by decide +kernel)
  rw [map_add,map_one,map_zero] at eq
  exact root_count c hp orbit hg.ne_zero (f X) (by rw [ev,(test _).mpr dvd_rfl])
    ne (add_right_cancel (per.trans eq.symm))

theorem prime {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (orbit : ∀ i : Fin d, ∀ j : Fin d, 2^i.val%p=2^j.val%p → i=j)
    {g : R} (dg : g.natDegree=d) (div : g ∣ X^p+1) (one : eval 1 g≠0) :
    Prime g := by
  have ng : g≠0 := by intro e; subst g; simp at one
  have nu : ¬IsUnit g := by
    rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree ng,dg]
    simp [Nat.ne_of_gt hd]
  apply Irreducible.prime
  rw [irreducible_iff_degree_lt g ng nu]
  intro r dr rd
  by_contra nr
  have nz : r≠0 := by
    intro hz; rw [hz,zero_dvd_iff] at rd; contradiction
  obtain ⟨v,pr,dv⟩:=WfDvdMonoid.exists_irreducible_factor nr nz
  have gv:=dvd_trans dv rd
  have v1 : eval 1 v≠0 := by
    obtain ⟨x,h⟩:=gv
    intro e
    apply one
    rw [h,eval_mul,e,zero_mul]
  have lo:=lower_degree hp orbit pr.prime (dvd_trans gv div) v1
  have hi:=natDegree_le_of_dvd dv nz
  rw [degree_eq_natDegree nz,dg] at dr
  have dr' : r.natDegree≤d/2 := by exact_mod_cast dr
  omega


theorem primitive41 : ∀ i : Fin 20, ∀ j : Fin 20, 2^i.val%41=2^j.val%41 → i=j := by
  decide +kernel
theorem primitive53 : ∀ i : Fin 52, ∀ j : Fin 52, 2^i.val%53=2^j.val%53 → i=j := by
  decide +kernel
theorem primitive61 : ∀ i : Fin 60, ∀ j : Fin 60, 2^i.val%61=2^j.val%61 → i=j := by
  decide +kernel

#print axioms prime
#print axioms primitive41
end
end PrimeOrbit
