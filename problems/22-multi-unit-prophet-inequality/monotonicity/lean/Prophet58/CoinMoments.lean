import Prophet58.CoinPolynomial
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Centering and second moments for the recursion and its factors. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial

variable {P Q : ℝ[X]} {x y : ℝ}

theorem mass_eq (P : ℝ[X]) : mass P = P.eval 1 := by
  unfold mass
  induction P using Polynomial.induction_on' with
  | add a b h k => rw [map_add,h,k,eval_add]
  | monomial n a => rw [on_atom,← C_mul_X_pow_eq_monomial];simp

theorem trial_mass (p : ℝ) (P : ℝ[X]) : mass (ber p * P) = mass P := by
  unfold mass
  rw [on_trial]
  ring

theorem trial_drift (p : ℝ) (h : mass P = 1) : drift (ber p * P) = drift P + p := by
  have e := drift_step P
  rw [h] at e
  unfold drift at e ⊢
  rw [on_step] at e
  rw [on_trial,e]
  ring

theorem trial_center (p : ℝ) (h : mass P = 1) (e : drift P = x) :
    centered (ber p * P) (x+p) = centered P x + p*(1-p) := by
  have v : centered (ber p * P) (x+p) =
      (1-p)*centered P (x+p) + p*centered (X*P) (x+p) := by
    rw [ber,add_mul,mul_assoc]
    unfold centered
    rw [map_add,on_scale,on_scale]
  rw [v,center_step,center_change _ (x+p) x,center_change _ (x+p-1) x,e,h]
  ring

theorem bin_moments (p : ℝ) (n : ℕ) :
    mass (ber p ^ n) = 1 ∧ drift (ber p ^ n) = n*p ∧
    centered (ber p ^ n) (n*p) = n*p*(1-p) := by
  induction n with
  | zero => simp [mass,drift,centered,count,on_one]
  | succ n ih =>
    rw [pow_succ',trial_mass,trial_drift p ih.1,Nat.cast_succ,add_mul,one_mul,
        trial_center p ih.1 ih.2.1,ih.1,ih.2.1,ih.2.2,add_mul]
    exact ⟨rfl,rfl,rfl⟩

theorem shift_drift (k : ℕ) (h : mass P = 1) :
    drift (X^k * P) = k + drift P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a : mass (X^k*P)=1 := by
      rw [mass_eq,eval_mul,eval_pow,eval_X,one_pow,one_mul,← mass_eq,h]
    rw [pow_succ',mul_assoc,drift_step,ih,a,Nat.cast_succ]
    ring

theorem shift_center (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    centered (X^j * P) (j+x) = centered P x := by
  rw [centered,on_shift,centered]
  simp

theorem shift_above (P : ℝ[X]) (j b : ℕ) :
    expect (above (j+b)) (X^j * P) = expect (above b) P := by
  rw [on_shift]
  simp [above]
  rfl

def transition (p : ℝ) (P Q : ℝ[X]) := C (1-p)*P + C p*(X*Q)

theorem recursion (p : ℝ) (P Q : ℝ[X]) (b : ℕ) :
    expect (above (b+1)) (transition p P Q) =
      (1-p)*expect (above (b+1)) P + p*expect (above b) Q := by
  simp only [transition,map_add,on_scale,on_step,above_next]

theorem combined (p : ℝ) (hP : mass P = 1) (hQ : mass Q = 1)
    (eP : drift P = x) (eQ : drift Q = y) {u : ℝ}
    (e : u = (1-p)*x+p*(y+1)) :
    mass (transition p P Q) = 1 ∧ drift (transition p P Q) = u ∧
    centered (transition p P Q) u = (1-p)*centered P x + p*centered Q y +
      p*(1-p)*(1+y-x)^2 := by
  refine ⟨?_,?_,?_⟩
  · unfold mass at hP hQ ⊢
    rw [transition,map_add,on_scale,on_scale,on_step,hP,hQ]
    ring
  · have z := drift_step Q
    rw [eQ,hQ] at z
    unfold drift at eP z ⊢
    rw [transition,map_add,on_scale,on_scale,eP,z,e]
  · have v : centered (transition p P Q) u =
        (1-p)*centered P u + p*centered (X * Q) u := by
      unfold centered transition
      rw [map_add,on_scale,on_scale]
    rw [v,center_step,center_change P u x,center_change Q (u-1) y,eP,eQ,hP,hQ,e]
    ring

end
end Prophet58.Coin
