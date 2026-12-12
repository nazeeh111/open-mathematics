import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.Ring

/-! Two algebraic steps for the common support obstruction. The first uses
relative primality in a decomposition domain, not a Bézout assumption. The
second works in an ordinary polynomial ring after clearing the negative row
powers of the two reciprocals. -/
namespace ArrayLifting

set_option maxHeartbeats 800000

section OddPart
variable {R K : Type*} [CommRing R] [IsDomain R]
  [CommRing K] [IsDomain K] [DecompositionMonoid K]

/-- The ideal (a,b) is saturated for the modulus p when reduction modulo p
is onto and the two reductions are relatively prime and the first is nonzero. -/
theorem saturate (ρ : R →+* K) (p a b : R) (hp : p ≠ 0)
    (onto : Function.Surjective ρ) (ker : ∀ x, ρ x = 0 ↔ p ∣ x)
    (ha : ρ a ≠ 0) (cop : IsRelPrime (ρ a) (ρ b))
    (t : ℕ) (m : R)
    (eq : ∃ l k, p^t * m = a*l + b*k) : ∃ l k, m = a*l + b*k := by
  induction t with
  | zero => simpa using eq
  | succ t ih =>
    obtain ⟨l,k,he⟩ := eq
    rw [pow_succ',mul_assoc] at he
    have zero : ρ a * ρ l + ρ b * ρ k = 0 := by
      have h := congrArg ρ he
      have e : ρ p = 0 := (ker p).mpr dvd_rfl
      simpa only [map_mul,map_add,e,zero_mul] using h.symm
    obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_left
      (show ρ a ∣ ρ b * ρ k from ⟨-ρ l,by
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans zero)⟩)
    obtain ⟨w,rfl⟩ := onto z
    have dk : p ∣ k - a*w := (ker _).mp (by rw [map_sub,map_mul,hz,sub_self])
    have dl : p ∣ l + b*w := by
      apply (ker _).mp
      apply (mul_left_cancel₀ ha)
      rw [mul_zero, map_add, map_mul]
      rw [hz] at zero
      calc
        _ = ρ a * ρ l + ρ b * (ρ a * ρ w) := by ring
        _ = 0 := zero
    obtain ⟨l',hl⟩ := dl
    obtain ⟨k',hk⟩ := dk
    apply ih
    refine ⟨l',k',mul_left_cancel₀ hp ?_⟩
    calc
      _ = a*(l+b*w)+b*(k-a*w) := by rw [he]; ring
      _ = _ := by rw [hl,hk]; ring
end OddPart

open Polynomial

section DyadicPart
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]

private theorem small_zero {a b d w : K[X]}
    (ha : a.coeff 0 ≠ 0) (cop : IsCoprime a b)
    (deg : w.natDegree ≤ a.natDegree) (zero : w.coeff 0 = 0)
    (rel : a*d+w*b=0) : d=0 ∧ w=0 := by
  have an : a ≠ 0 := by intro e; simp [e] at ha
  have div : a ∣ w*b :=
    ⟨-d,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans rel)⟩
  have wz : w=0 := by
    obtain ⟨j,he⟩ := cop.dvd_of_dvd_mul_right div
    by_cases hj : j=0
    · rw [he,hj,mul_zero]
    rw [he,natDegree_mul an hj] at deg
    have jc : j=C (j.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [he,jc,coeff_mul_C] at zero
    have jz := (mul_eq_zero.mp zero).resolve_left ha
    rw [he,jc,jz,map_zero,mul_zero]
  rw [wz,zero_mul,add_zero] at rel
  exact ⟨(mul_eq_zero.mp rel).resolve_left an,wz⟩

omit [IsDomain R] in
private theorem mod_zero (ρ : R →+* K) (p : R) (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (f : R[X]) : f.map ρ=0 ↔ C p ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    apply (ker _).mp
    rw [← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,coeff_zero]
    exact (ker _).mpr (h i)

/-- With the degree and constant-term normalization, division by p propagates
to the two unknowns of a modular polynomial relation. -/
theorem lift_relation (ρ : R →+* K) (p : R) (hp : p ≠ 0)
    (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (a b : R[X]) (ha : (a.map ρ).coeff 0 ≠ 0)
    (cop : IsCoprime (a.map ρ) (b.map ρ))
    (t : ℕ) (d w : R[X]) (deg : w.natDegree ≤ (a.map ρ).natDegree)
    (zero : w.coeff 0=0)
    (he : (C p)^t ∣ a*d+w*b) : (C p)^t ∣ d ∧ (C p)^t ∣ w := by
  induction t generalizing d w with
  | zero => simp
  | succ t ih =>
    have hp' : C p ≠ 0 := C_ne_zero.mpr hp
    rw [pow_succ'] at he ⊢
    obtain ⟨e,ee⟩ := he
    have he' : (a*d+w*b).map ρ=0 :=
      (mod_zero ρ p ker _).mpr ⟨(C p)^t*e,by rw [ee,mul_assoc]⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at he'
    have deg' : (w.map ρ).natDegree ≤ (a.map ρ).natDegree :=
      natDegree_map_le.trans deg
    have zero' : (w.map ρ).coeff 0=0 := by rw [coeff_map,zero,map_zero]
    obtain ⟨dz,wz⟩ := small_zero ha cop deg' zero' he'
    obtain ⟨d',rfl⟩ := (mod_zero ρ p ker d).mp dz
    obtain ⟨w',rfl⟩ := (mod_zero ρ p ker w).mp wz
    rw [natDegree_C_mul hp] at deg
    rw [coeff_C_mul] at zero
    have hz := (mul_eq_zero.mp zero).resolve_left hp
    have eq : (C p)^t ∣ a*d'+w'*b := by
      refine ⟨e,mul_left_cancel₀ hp' ?_⟩
      calc
        _ = a*(C p*d')+(C p*w')*b := by ring
        _ = _ := by rw [ee,mul_assoc]
    obtain ⟨d1,w1⟩ := ih d' w' deg hz eq
    exact ⟨mul_dvd_mul_left _ d1,mul_dvd_mul_left _ w1⟩

/-- A and B are the two signings, D and E represent their reciprocals in the
common shifted width. The conclusion gives proportionality and the opposite
relation on reciprocals, with no division by a leading coefficient. -/
theorem proportional (ρ : R →+* K) (p : R) (hp : p ≠ 0)
    (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (A B D E : R[X]) (ha : (A.map ρ).coeff 0 ≠ 0)
    (cop : IsCoprime (A.map ρ) (E.map ρ))
    (degA : A.natDegree ≤ (A.map ρ).natDegree)
    (degB : B.natDegree ≤ (A.map ρ).natDegree)
    (t : ℕ) (norm : (C p)^t ∣ A*D+B*E) :
    (C p)^t ∣ C (A.coeff 0)*D+C (B.coeff 0)*E ∧
    (C p)^t ∣ C (A.coeff 0)*B-C (B.coeff 0)*A := by
  apply lift_relation ρ p hp ker A E ha cop t
  · exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans degB) ((natDegree_C_mul_le _ _).trans degA))
  · rw [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm,sub_self]
  · convert dvd_mul_of_dvd_right norm (C (A.coeff 0)) using 1
    ring

/-- In the localization where the initial coefficient is a unit, the row
norm identity holds to the same precision for each pair of rows separately. -/
theorem row_norms (ρ : R →+* K) (p : R) (hp : p ≠ 0)
    (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (A B D E : R[X]) (ha : (A.map ρ).coeff 0 ≠ 0)
    (initial : IsUnit (A.coeff 0))
    (cop : IsCoprime (A.map ρ) (E.map ρ))
    (degA : A.natDegree ≤ (A.map ρ).natDegree)
    (degB : B.natDegree ≤ (A.map ρ).natDegree)
    (t : ℕ) (norm : (C p)^t ∣ A*D+B*E)
    (i j : ℕ) : p^t ∣ A.coeff i * D.coeff j + B.coeff i * E.coeff j := by
  obtain ⟨h,k⟩ := proportional ρ p hp ker A B D E ha cop degA degB t norm
  rw [← map_pow, C_dvd_iff_dvd_coeff] at h k
  have h1 := h j
  have h2 := k i
  rw [coeff_add,coeff_C_mul,coeff_C_mul] at h1
  rw [coeff_sub,coeff_C_mul,coeff_C_mul] at h2
  have comb : p^t ∣ A.coeff 0 * (A.coeff i * D.coeff j + B.coeff i * E.coeff j) := by
    convert dvd_add (dvd_mul_of_dvd_right h1 (A.coeff i)) (dvd_mul_of_dvd_right h2 (E.coeff j)) using 1
    ring
  obtain ⟨r,hr⟩ := initial.exists_left_inv
  have ans := dvd_mul_of_dvd_right comb r
  rwa [← mul_assoc,hr,one_mul] at ans

end DyadicPart

#print axioms saturate
#print axioms lift_relation
#print axioms proportional
#print axioms row_norms
end ArrayLifting
