import PrimeOrders
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! An agreement mask alternating in blocks of width d forces a
specific congruence for the coefficientwise intersection. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open ValuationCases NormalizedPair
namespace FourPrimeSearch
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
local notation "F" => ZMod 2

variable {d n p : ℕ} {h k S V : F[X]}

def common (n : ℕ) (r s : Row) := Low n (fun i =>
    agree n r s i && agree n r (FromGolay.reflect n s) i)

theorem common_coeff (n : ℕ) (r s : Row) (i : ℕ) :
    (common n r s).coeff i=(A n r s).coeff i*(B n r s).coeff i := by
  simp only [common,A,B,Low,mask_coeff]
  cases ha : agree n r s i <;> cases hb : agree n r (FromGolay.reflect n s) i <;>
    by_cases h : i<n <;> simp [h]

theorem quotient_product {S T P Q : F[X]} (np : P≠0) (nq : Q≠0)
    (prod : P*Q=Full n) (l : S=P*h) (r : T=Q*k)
    (norm : S*T=Full n*V) : h*k=V := by
  apply mul_left_cancel₀ (mul_ne_zero np nq)
  rw [l,r,←prod] at norm
  rw [←norm]
  ring

private theorem flat {i : ℕ} (hi : i<n) (hl : h.natDegree ≤ i) :
    (h * Full n).coeff i=eval 1 h := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map,
      eval_eq_sum_range' (show h.natDegree < i+1 by omega)]
  apply Finset.sum_congr rfl
  intro j _
  change h.coeff j*(Full n).coeff (i-j) = _
  rw [full_coeff,if_pos (by omega),one_pow]

theorem alternating (norm : S*(1+X^d)=h*Full n)
    (deg : h.natDegree<d) (odd : eval 1 h=1)
    (i : ℕ) (hi : i<n) (le : d ≤ i) :
    S.coeff i + S.coeff (i-d)=1 := by
  have e := congrArg (fun q : F[X] => q.coeff i) norm
  dsimp only at e
  rw [mul_add,mul_one,coeff_add,coeff_mul_X_pow',if_pos le,
      flat hi (by omega),odd] at e
  exact e

theorem overlap (norm : S*(1+X^d)=h*Full n)
    (dh : h.natDegree<d) (odd : eval 1 h=1) (dk : k.natDegree+d<n)
    (eq : ∀ i, V.coeff i=S.coeff i*((1+X^d)*k).coeff i) :
    1+X^d ∣ V+k := by
  let g := fun i => (1+S.coeff i)*k.coeff i
  let W : F[X] := ∑ i ∈ Finset.range n, C (g i) * X^i
  have coeffW (i : ℕ) : W.coeff i=g i := by
    simp only [W,finset_sum_coeff,coeff_C_mul,coeff_X_pow]
    by_cases e : i<n
    · simp [e]
    · have z : g i=0 := by
        simp [g,coeff_eq_zero_of_natDegree_lt (show k.natDegree < i by omega)]
      simp [e,z]
  refine ⟨W,?_⟩
  ext i
  rw [coeff_add,eq,mul_comm (1+X^d) k,mul_comm (1+X^d) W,
      mul_add k,mul_one,coeff_add,coeff_mul_X_pow',
      mul_add W,mul_one,coeff_add,coeff_mul_X_pow',coeffW]
  by_cases le : d ≤ i
  · rw [if_pos le,if_pos le,coeffW]
    by_cases hi : i<n
    · have e := alternating norm dh odd i hi le
      have sub : 1+S.coeff (i-d) = S.coeff i := by
        calc
          _ = (S.coeff i+S.coeff (i-d))+S.coeff (i-d) := by rw [e]
          _ = _ := by rw [add_assoc,←two_mul,show (2:F)=0 by decide,zero_mul,add_zero]
      unfold g
      rw [sub]
      ring
    · have z := coeff_eq_zero_of_natDegree_lt (show k.natDegree < i-d by omega)
      simp [g,z]
      ring
  · simp [le,g]
    ring

theorem quarter (big : 2<p) (hp : Prime (Full p))
    (norm : S*(1+X^p)=h*Full (4*p))
    (dh : h.natDegree<p) (odd : eval 1 h=1)
    (dk : k.natDegree+p<4*p) (unit : ¬Full p ∣ k)
    (eq : ∀ i, (h*k).coeff i=S.coeff i*((1+X^p)*k).coeff i) :
    h=1 := by
  have div := overlap norm dh odd dk eq
  rw [add_comm (1:F[X]) (X^p),geom] at div
  have u : Full p ∣ (h+1)*k := by
    rw [add_mul,one_mul]
    exact dvd_trans (dvd_mul_left _ _) div
  have high := (hp.dvd_or_dvd u).resolve_right unit
  have low : t ∣ h+1 := by
    rw [t_eq]
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot,eval_add,eval_one,odd]
    decide +kernel
  have whole := divides big hp (u:=1) (a:=1) (x:=h+1)
    (by simpa using low) (by simpa using high)
  have zero : h+1=0 := by
    by_contra ne
    have q := natDegree_le_of_dvd whole ne
    have side := natDegree_add_le h (1:F[X])
    rw [deg big hp,Nat.mul_one] at q
    rw [natDegree_one] at side
    omega
  apply add_right_cancel (b:=(1:F[X]))
  rw [zero,twice]

#print axioms quarter
end
end FourPrimeSearch
