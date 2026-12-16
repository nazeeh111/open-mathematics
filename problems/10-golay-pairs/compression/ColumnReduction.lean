import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Tactic.Ring

/-! A determinant obstruction for two polynomial columns. The coefficient
reduction can be any surjection onto a Euclidean domain with nonzero
principal kernel. In the application one clears the negative y powers
and uses Z[y] → F₂[y], working in a further indeterminate x.

An exact unimodular lift is unnecessary. The determinant of the column
operation only needs to be 1 after reduction. This allows the use of a
single lifted Bézout combination at each step. -/
namespace ColumnReduction
open Polynomial
set_option maxHeartbeats 1000000

section Elementary
variable {K : Type*} [EuclideanDomain K]

private theorem scalar_step (h b : K) (nz : h ≠ 0) :
    ∃ g r s u v : K, g ≠ 0 ∧ r*h + s*b = g ∧ -v*h + u*b = 0 ∧ r*u + s*v = 1 := by
  classical
  let g := EuclideanDomain.gcd h b
  obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left h b
  obtain ⟨v,hv⟩ := EuclideanDomain.gcd_dvd_right h b
  change h = g * u at hu
  change b = g * v at hv
  have gn : g ≠ 0 := by
    intro e
    exact nz (by rw [hu,e,zero_mul])
  let r := EuclideanDomain.gcdA h b
  let s := EuclideanDomain.gcdB h b
  have hr : r*h+s*b=g := by
    rw [mul_comm r, mul_comm s]
    exact (EuclideanDomain.gcd_eq_gcd_ab h b).symm
  refine ⟨g,r,s,u,v,gn,hr,?_,mul_left_cancel₀ gn ?_⟩
  · rw [hu,hv]
    ring
  · calc
      g * (r*u+s*v) = r*(g*u) + s*(g*v) := by ring
      _ = g * 1 := by rw [← hu,← hv,hr,mul_one]

variable [DecompositionMonoid K[X]]

private theorem multiplier (P Q L N : K[X]) (pn : P ≠ 0)
    (cop : IsRelPrime P Q) (deg : L.natDegree ≤ P.natDegree)
    (eq : P*N = Q*L) :
    ∃ b : K, L = C b * P ∧ N = C b * Q := by
  obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left (show P ∣ Q * L from ⟨N,eq.symm⟩)
  have d : w.natDegree = 0 := by
    by_cases z : w=0
    · simp [z]
    rw [hw,natDegree_mul pn z] at deg
    omega
  have e : L = C (w.coeff 0) * P := by
    rw [hw, mul_comm P, ← eq_C_of_natDegree_eq_zero d]
  refine ⟨w.coeff 0,e,mul_left_cancel₀ pn ?_⟩
  rw [eq,e]
  ring
end Elementary

section Columns
variable {R K : Type*} [CommRing R] [IsDomain R] [EuclideanDomain K]

private noncomputable def combine (r s : R) (a b : R[X]) := C r*a+C s*b

omit [IsDomain R] in
private theorem combine_deg (r s : R) {a b : R[X]} {q : ℕ}
    (ha : a.natDegree ≤ q) (hb : b.natDegree ≤ q) :
    (combine r s a b).natDegree ≤ q := by
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans ha) ((natDegree_C_mul_le _ _).trans hb))

omit [IsDomain R] in
private theorem combine_map (ρ : R →+* K) (r s : R) {a b : R[X]}
    {h k : K} {P : K[X]} (ha : a.map ρ = C h * P) (hb : b.map ρ = C k * P) :
    (combine r s a b).map ρ = C (ρ r*h+ρ s*k) * P := by
  simp only [combine, Polynomial.map_add, Polynomial.map_mul, map_C,ha,hb,map_add,map_mul]
  ring

omit [IsDomain R] in
private theorem divide (ρ : R →+* K) (p : R) (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (f : R[X]) (zero : f.map ρ=0) : C p ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ker _).mp
  rw [← coeff_map,zero,coeff_zero]

omit [IsDomain R] in
private theorem determinant (r s u v : R) (a b c d : R[X]) :
    combine r s a b * combine (-v) u c d - combine r s c d * combine (-v) u a b
      = C (r*u+s*v) * (a*d-c*b) := by
  simp only [combine,map_neg,map_add,map_mul]
  ring

variable [DecompositionMonoid K[X]]

/-- Remove all powers of p from a determinant of bounded degree columns.
If a nonzero reduced first column is a scalar multiple of the primitive
vector (P,Q), the reduced residual determinant lies in (P,Q). -/
theorem reduce_columns (ρ : R →+* K) (p : R) (hp : p ≠ 0)
    (onto : Function.Surjective ρ) (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (P Q : K[X]) (pn : P ≠ 0) (cop : IsRelPrime P Q)
    (t : ℕ) (a b c d w : R[X]) (h : K) (hn : h ≠ 0)
    (ha : a.map ρ = C h * P) (hc : c.map ρ = C h * Q)
    (da : a.natDegree ≤ P.natDegree) (db : b.natDegree ≤ P.natDegree)
    (eq : a*d - c*b = (C p)^t * w) :
    ∃ U V : K[X], w.map ρ = P*U + Q*V := by
  induction t generalizing a b c d w h with
  | zero =>
    rw [pow_zero,one_mul] at eq
    refine ⟨C h * d.map ρ,-(C h * b.map ρ),?_⟩
    rw [← eq,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,ha,hc]
    ring
  | succ t ih =>
    rw [pow_succ',mul_assoc] at eq
    have eq' : P * d.map ρ = Q * b.map ρ := by
      have e := congrArg (fun f : R[X] => f.map ρ) eq
      have z : ρ p = 0 := (ker p).mpr dvd_rfl
      dsimp only at e
      rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
        Polynomial.map_mul,map_C,z,map_zero,zero_mul,ha,hc,sub_eq_zero,
        mul_assoc,mul_assoc] at e
      exact mul_left_cancel₀ (C_ne_zero.mpr hn) e
    obtain ⟨k,hb,hd⟩ := multiplier P Q _ _ pn cop (natDegree_map_le.trans db) eq'
    obtain ⟨g,r,s,u,v,gn,fg,sg,unit⟩ := scalar_step h k hn
    obtain ⟨r',rr⟩ := onto r
    obtain ⟨s',ss⟩ := onto s
    obtain ⟨u',uu⟩ := onto u
    obtain ⟨v',vv⟩ := onto v
    have first : (combine r' s' a b).map ρ = C g * P := by
      rw [combine_map ρ r' s' ha hb,rr,ss,fg]
    have second : (combine r' s' c d).map ρ = C g * Q := by
      rw [combine_map ρ r' s' hc hd,rr,ss,fg]
    obtain ⟨b',eb⟩ := divide ρ p ker (combine (-v') u' a b) (by
      rw [combine_map ρ _ _ ha hb,map_neg,vv,uu,sg,map_zero,zero_mul])
    obtain ⟨d',ed⟩ := divide ρ p ker (combine (-v') u' c d) (by
      rw [combine_map ρ _ _ hc hd,map_neg,vv,uu,sg,map_zero,zero_mul])
    have db' : b'.natDegree ≤ P.natDegree := by
      have e := combine_deg (-v') u' da db
      rwa [eb,natDegree_C_mul hp] at e
    let w' := C (r'*u'+s'*v') * w
    have new_eq : combine r' s' a b * d' - combine r' s' c d * b' = (C p)^t * w' := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hp)
      calc
        _ = combine r' s' a b * (C p * d') - combine r' s' c d * (C p * b') := by ring
        _ = _ := by
          rw [← ed,← eb,determinant,eq]
          unfold w'
          ring
    have final := ih _ _ _ _ w' g gn first second (combine_deg _ _ da db) db' new_eq
    have same : w'.map ρ = w.map ρ := by
      unfold w'
      rw [Polynomial.map_mul,map_C,map_add,map_mul,map_mul,rr,ss,uu,vv,unit,map_one,one_mul]
    rw [same] at final
    exact final

/-- In the array application the even norm is an exact p-power times a
scalar and a monomial. The assertion keeps both factors in the residue ring. -/
theorem monomial (ρ : R →+* K) (p : R) (hp : p ≠ 0)
    (onto : Function.Surjective ρ) (ker : ∀ x, ρ x=0 ↔ p ∣ x)
    (P Q : K[X]) (pn : P ≠ 0) (cop : IsRelPrime P Q)
    (t q : ℕ) (a b c d : R[X]) (h : K) (hn : h ≠ 0)
    (ha : a.map ρ = C h * P) (hc : c.map ρ = C h * Q)
    (da : a.natDegree ≤ P.natDegree) (db : b.natDegree ≤ P.natDegree)
    (l : R) (eq : a*d - c*b = (C p)^t * (C l * X^q)) :
    ∃ U V : K[X], C (ρ l) * X^q = P*U + Q*V := by
  obtain ⟨U,V,e⟩ := reduce_columns ρ p hp onto ker P Q pn cop t a b c d _ h hn ha hc da db eq
  exact ⟨U,V,by simpa only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X] using e⟩

end Columns

#print axioms reduce_columns
#print axioms monomial
end ColumnReduction
