import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear statistics of finite counting laws, encoded by polynomials. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial

def expect (h : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun i => h i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

def ber (p : ℝ) : ℝ[X] := C (1-p) + C p * X

def above (b : ℕ) (i : ℕ) : ℝ := max ((i:ℝ)-b) 0

def count (i : ℕ) : ℝ := i

def mass (P : ℝ[X]) := expect (fun _ => 1) P

def drift (P : ℝ[X]) := expect count P

def centered (P : ℝ[X]) (x : ℝ) := expect (fun i => ((i:ℝ)-x)^2) P

theorem on_atom (h : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    expect h (monomial i a) = h i*a := by
  change (monomial i a : ℝ[X]).sum (fun j c => h j*c) = _
  exact sum_monomial_index a _ (mul_zero _)

theorem on_one (h : ℕ → ℝ) : expect h 1 = h 0 := by
  simpa using on_atom h 0 1

theorem on_shift (h : ℕ → ℝ) (P : ℝ[X]) (r : ℕ) :
    expect h (X^r * P) = expect (fun i => h (r+i)) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [show X^r * monomial n a = monomial (r+n) a by
      rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,pow_add]; ring,
      on_atom,on_atom]

theorem on_step (h : ℕ → ℝ) (P : ℝ[X]) :
    expect h (X * P) = expect (fun i => h (i+1)) P := by
  simpa [add_comm] using on_shift h P 1

theorem on_scale (h : ℕ → ℝ) (P : ℝ[X]) (a : ℝ) :
    expect h (C a * P) = a*expect h P := by rw [C_mul',map_smul,smul_eq_mul]

theorem on_trial (h : ℕ → ℝ) (P : ℝ[X]) (a : ℝ) :
    expect h (ber a * P) =
      (1-a)*expect h P + a*expect (fun i => h (i+1)) P := by
  rw [ber,add_mul,map_add,mul_assoc,on_scale,on_scale,on_step]

theorem linear (P : ℝ[X]) (h g : ℕ → ℝ) (a b : ℝ) :
    expect (fun i => a*h i+b*g i) P = a*expect h P+b*expect g P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | monomial n c => rw [on_atom,on_atom,on_atom]; ring

theorem drift_step (P : ℝ[X]) : drift (X * P) = drift P + mass P := by
  rw [drift,on_step]
  have e := linear P count (fun _ => 1) 1 1
  simpa [drift,mass,count] using e

theorem center_change (P : ℝ[X]) (x y : ℝ) :
    centered P x = centered P y + 2*(y-x)*(drift P-y*mass P)+(y-x)^2*mass P := by
  unfold centered drift mass
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | monomial n c => simp only [on_atom,count]; ring

theorem center_step (P : ℝ[X]) (x : ℝ) :
    centered (X * P) x = centered P (x-1) := by
  rw [centered,on_step,centered]
  congr 2
  funext i
  push_cast
  ring

theorem above_zero (i : ℕ) : above 0 i = count i := by
  simp [above,count]

theorem above_next (i b : ℕ) : above (b+1) (i+1) = above b i := by
  simp [above]

theorem above_dirac (b : ℕ) : above b 0 = 0 := by simp [above]

end
end Prophet58.Coin
