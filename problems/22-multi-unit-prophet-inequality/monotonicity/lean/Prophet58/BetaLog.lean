import Prophet58.Information
import Prophet58.Supply

/-!
Integer beta-log integrals by a one-variable antiderivative and a
recurrence in the second parameter. Endpoint differentiability of log
is not used.
-/

namespace Prophet58.Beta
noncomputable section
open Real MeasureTheory Set

def harmonic : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonic n + 1/((n:ℝ)+1)

theorem harmonic_next (n : ℕ) : harmonic (n+1) = harmonic n + 1/((n:ℝ)+1) := rfl

def logWeight (k m : ℕ) (x : ℝ) := dens (k+1) m x * log x
def logMass (k m : ℕ) := ∫ x in (0:ℝ)..1, logWeight k m x

theorem log_cont (k m : ℕ) : Continuous (logWeight k m) := by
  have h : logWeight k m = fun x => dens k m x * (x * log x) := by
    funext x
    unfold logWeight dens
    rw [pow_succ]
    ring
  rw [h]
  exact (Threshold.dens_cont _ _).mul continuous_mul_log

theorem log_zero (k : ℕ) : logMass k 0 = -(1/((k:ℝ)+2)^2) := by
  let F := fun x : ℝ => x^(k+2) * log x / ((k:ℝ)+2) - x^(k+2) / ((k:ℝ)+2)^2
  have eq : F = fun x => x^(k+1) * (x*log x) / ((k:ℝ)+2) - x^(k+2) / ((k:ℝ)+2)^2 := by
    funext x
    unfold F
    rw [pow_succ x (k+1)]
    ring
  have cf : Continuous F := by
    rw [eq]
    exact (((continuous_id'.pow _).mul continuous_mul_log).div_const _).sub
      ((continuous_id'.pow _).div_const _)
  have der : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (logWeight k 0 x) x := by
    intro x hx
    have h := hasDerivAt_pow (k+2) x
    have hl := hasDerivAt_log hx.1.ne'
    unfold F
    convert (((h.mul hl).div_const ((k:ℝ)+2)).sub
        (h.div_const (((k:ℝ)+2)^2))) using 1
    unfold logWeight dens
    simp only [Nat.add_sub_cancel,pow_zero,mul_one,Nat.cast_add,Nat.cast_ofNat,
      show k+2-1=k+1 by omega]
    rw [pow_succ x (k+1)]
    have e := hx.1
    field_simp
    ring
  rw [logMass,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    cf.continuousOn der ((log_cont k 0).intervalIntegrable 0 1)]
  simp [F]

theorem log_step (k m : ℕ) : logMass k (m+1) = logMass k m - logMass (k+1) m := by
  have h : logWeight k (m+1) = fun x => logWeight k m x - logWeight (k+1) m x := by
    funext x
    unfold logWeight dens
    rw [pow_succ (1-x),pow_succ x (k+1)]
    ring
  rw [logMass,h,intervalIntegral.integral_sub ((log_cont k m).intervalIntegrable 0 1)
    ((log_cont (k+1) m).intervalIntegrable 0 1)]
  rfl

theorem log_mean (k m : ℕ) :
    norm (k+1) m * logMass k m = harmonic (k+1) - harmonic (k+m+2) := by
  induction m generalizing k with
  | zero =>
    rw [norm_zero,log_zero,Nat.add_zero,harmonic_next (k+1),Nat.cast_succ,
      show (k:ℝ)+1+1=k+2 by ring]
    field_simp
    ring
  | succ m ih =>
    have h := coefficient (k+1) m
    have l := left_coeff (k+1) m
    have f := ih (k+1)
    have g := ih k
    rw [show k+1+m+2=k+m+2+1 by omega,harmonic_next (k+m+2),harmonic_next (k+1)] at f
    rw [show k+(m+1)+2=k+m+2+1 by omega,harmonic_next (k+m+2),log_step]
    push_cast at h l f ⊢
    apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    rw [← mul_assoc,mul_comm ((m:ℝ)+1) _,h,mul_sub]
    have t := congrArg (fun z => z * logMass (k+1) m) l
    have e : ((k:ℝ)+m+2+1) * (1/((k:ℝ)+m+2+1)) = 1 :=
      mul_one_div_cancel (by positivity)
    have b : ((k:ℝ)+1+1) * (1/((k:ℝ)+1+1)) = 1 :=
      mul_one_div_cancel (by positivity)
    dsimp at t
    linarith only [t,congrArg (fun z => ((k:ℝ)+1+m+2)*z) g,
      congrArg (fun z => ((k:ℝ)+1+1)*z) f,e,b]

end
end Prophet58.Beta
