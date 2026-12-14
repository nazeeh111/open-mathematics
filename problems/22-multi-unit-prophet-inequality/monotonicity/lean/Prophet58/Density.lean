import Prophet58.Beta
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Derivatives of the beta polynomials, including both zero exponents. -/

namespace Prophet58.Beta
noncomputable section

def dens (k m : ℕ) (x : ℝ) := x^k * (1-x)^m

def slope (k m : ℕ) (x : ℝ) :=
  (k:ℝ)*dens (k-1) m x - (m:ℝ)*dens k (m-1) x

theorem density_deriv (k m : ℕ) (x : ℝ) :
    HasDerivAt (dens k m) (slope k m x) x := by
  refine ((hasDerivAt_pow k x).mul (((hasDerivAt_id' x).const_sub 1).pow m)).congr_deriv ?_
  unfold slope dens
  ring

theorem mass_deriv (k m : ℕ) (x : ℝ) :
    HasDerivAt (dens (k+1) (m+1))
      (((k:ℝ)+m+2)*dens k (m+1) x - (m+1:ℝ)*dens k m x) x := by
  apply (density_deriv _ _ _).congr_deriv
  simp only [slope,dens,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
  ring

theorem density_identity (k m : ℕ) (q x : ℝ) :
    2*dens k m x+(x-q)*slope k m x =
     ((k:ℝ)+m+2)*dens k m x - q*k*dens (k-1) m x -
      (1-q)*m*dens k (m-1) x := by
  have hk : (k:ℝ)*x*dens (k-1) m x = k*dens k m x := by
    cases k with
    | zero => simp
    | succ i => simp only [Nat.succ_sub_one,dens,pow_succ]; ring
  have hm : (m:ℝ)*(1-x)*dens k (m-1) x = m*dens k m x := by
    cases m with
    | zero => simp
    | succ i => simp only [Nat.succ_sub_one,dens,pow_succ]; ring
  unfold slope
  linarith only [hk,hm]

/-- The integrand which vanishes on average up to the boundary term. -/
def correction (k m : ℕ) (q x : ℝ) : ℝ :=
  (((k:ℝ)+m+2)*dens k m x - q*k*dens (k-1) m x -
      (1-q)*m*dens k (m-1) x)*min x q - q*dens k m x

theorem correction_left (k m : ℕ) (q x : ℝ) (hx : x ≤ q) :
    HasDerivAt (fun y => (y-q)*dens k m y*y) (correction k m q x) x := by
  refine ((((hasDerivAt_id' x).sub_const q).mul (density_deriv k m x)).mul
          (hasDerivAt_id' x)).congr_deriv ?_
  rw [correction, ← density_identity, min_eq_left hx]
  ring

theorem correction_right (k m : ℕ) (q x : ℝ) (hx : q ≤ x) :
    HasDerivAt (fun y => (y-q)*dens k m y*q) (correction k m q x) x := by
  refine ((((hasDerivAt_id' x).sub_const q).mul (density_deriv k m x)).mul_const q).congr_deriv ?_
  rw [correction, ← density_identity, min_eq_right hx]
  ring

theorem norm_zero (k : ℕ) : norm k 0 = k+1 := by
  simp only [norm, Nat.add_zero, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_succ, Nat.cast_zero,zero_add]
  have h : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  exact mul_div_cancel_right₀ _ h

theorem norm_flip (k m : ℕ) : norm k m = norm m k := by
  unfold norm
  rw [Nat.add_comm k m, mul_comm]

theorem left_coeff (k m : ℕ) :
    norm (k+1) m * (k+1:ℝ) = ((k:ℝ)+m+2)* norm k m := by
  rw [norm_flip,coefficient,add_comm (m:ℝ) k,norm_flip m k]

end
end Prophet58.Beta
