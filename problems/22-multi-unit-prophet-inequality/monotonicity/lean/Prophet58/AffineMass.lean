import Prophet58.AffinePricing
import Prophet58.AffineTail

/-! Integer evaluation of the beta tail, with the positive
denominator retained. -/
namespace Prophet58.Affine.Grid
noncomputable section
open Calibration

theorem rise_eq (k m : ℕ) :
    (rise k (m+1):ℝ) = m.factorial*Beta.norm k m := by
  induction m with
  | zero => simp [rise,Beta.norm_zero]
  | succ m ih =>
    rw [rise,Nat.cast_mul,ih,Nat.factorial_succ m]
    push_cast
    linarith only [congrArg (fun z : ℝ => m.factorial*z) (Beta.coefficient k m)]

theorem positive_den (k m : ℕ) : 0 < (den k m:ℝ) := by
  have h : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold den
  push_cast
  have hp : 0 < (P:ℝ) := by norm_num [P]
  positivity

theorem succ_den (k m : ℕ) :
    (den k (m+1):ℝ) = (P:ℝ)*(m+1:ℝ)*den k m := by
  unfold den
  rw [Nat.factorial_succ m]
  push_cast
  rw [pow_succ (P:ℝ) m]
  ring

theorem single_mass (k m q : ℕ) (h : q ≤ P) :
    (P:ℝ)*den k m*Beta.norm k m*Beta.dens (k+1) (m+1) ((q:ℝ)/P) =
      rise k (m+1)*(q:ℝ)^(k+1)*((↑(P-q:ℕ):ℝ))^(m+1) := by
  have hp : 0 < (P:ℝ) := by norm_num [P]
  rw [rise_eq,Beta.dens,den,Nat.cast_sub h,
    show (1:ℝ)-q/(P:ℝ) = ((P:ℝ)-q)/P by field_simp]
  push_cast
  rw [div_pow,div_pow,pow_succ (P:ℝ) m]
  field_simp
  ring

theorem exact_mass (k m q : ℕ) (h : q ≤ P) :
    (filled k q m:ℝ) = den k m*(1-betaTail k m (q/(P:ℝ))) := by
  induction m with
  | zero =>
    rw [none_left,filled,den]
    simp only [Nat.factorial_zero,pow_zero,mul_one,one_mul,Nat.cast_pow,div_pow]
    have hp : 0 < (P:ℝ) := by norm_num [P]
    field_simp
  | succ m ih =>
    rw [filled,Nat.cast_add,Nat.cast_mul,ih,succ_den]
    push_cast
    rw [← single_mass k m q h]
    linarith only [congrArg (fun u : ℝ => (P:ℝ)*den k m*u)
      (next_rejection k m (q/(P:ℝ)))]

theorem integral_price (k m q c : ℕ) (hq : q ≤ P)
    (h : m*S*den k m ≤ c*den k m+m*S*filled k q m) :
    m*betaTail k m (q/(P:ℝ)) ≤ c/(S:ℝ) := by
  have t : (m:ℝ)*S*den k m ≤ c*(den k m:ℝ)+m*(S:ℝ)*filled k q m := by exact_mod_cast h
  rw [exact_mass k m q hq] at t
  rw [le_div_iff₀ (show 0 < (S:ℝ) by norm_num [S])]
  apply le_of_mul_le_mul_right _ (positive_den k m)
  linarith only [t]

end
end Prophet58.Affine.Grid
