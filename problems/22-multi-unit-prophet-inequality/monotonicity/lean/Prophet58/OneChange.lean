import Prophet58.Supply
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Change the one-choice beta supply by a power substitution. -/

namespace Prophet58.One
noncomputable section
open Real Set Threshold

def exponent (m : ℕ) := (m+2:ℝ)/(m+1:ℝ)
def survive (m : ℕ) (p : ℝ) := (1-p) ^ exponent m
def move (m : ℕ) (p : ℝ) := 1 - survive m p

theorem exponent_pos (m : ℕ) : 0 < exponent m := by unfold exponent; positivity

theorem continuous_move (m : ℕ) : Continuous (move m) :=
  continuous_const.sub ((continuous_const.sub continuous_id').rpow_const
    (fun _ => Or.inr (exponent_pos m).le))

variable (m : ℕ) {p t : ℝ} {f : ℝ → ℝ}

theorem move_mem (hp : p ∈ unit) : move m p ∈ unit := by
  have s := sub_nonneg.mpr hp.2
  have h := rpow_le_one s (sub_le_self _ hp.1) (exponent_pos m).le
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (rpow_nonneg s _)⟩

@[simp] theorem move_zero : move m 0 = 0 := by simp [move,survive]

@[simp] theorem move_one : move m 1 = 1 := by
  simp [move,survive,Real.zero_rpow (exponent_pos m).ne']

theorem survival (hp : p < 1) :
    0 < survive m p ∧
    (m+2:ℝ)*log (1-p) = ((m+2:ℝ)-1)*log (survive m p) := by
  have h := sub_pos.mpr hp
  refine ⟨rpow_pos_of_pos h _,?_⟩
  rw [survive,log_rpow h,exponent]
  field_simp
  ring

theorem along (ht : 0 ≤ t) :
    move m (1-t^(m+1))=1-t^(m+2) := by
  rw [move,survive,sub_sub_cancel,← rpow_natCast_mul ht,exponent]
  rw [Nat.cast_succ,mul_div_cancel₀ _ (show (m+1:ℝ) ≠ 0 by positivity),
    show (m+2:ℝ) = ↑(m+2:ℕ) by push_cast; rfl,rpow_natCast]

theorem supply_one (f : ℝ → ℝ) :
    supply 0 m f = (m+2:ℝ)*((m+1:ℝ)*
        (∫ p in (0:ℝ)..1, (1-p)^m*f p)) := by
  have h : (↑m.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  simp only [supply,Beta.norm,Beta.dens,Nat.zero_add,Nat.factorial_zero,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_succ,pow_zero,one_mul,zero_add,
    mul_div_cancel_right₀ _ h]

theorem change_density (r : ℕ) (hf : Continuous f) :
    (∫ p in (0:ℝ)..1, (1-p)^m * f p) =
      (r+1:ℝ)*(∫ t in (0:ℝ)..1, t^((r+1)*m+r) * f (1-t^(r+1))) := by
  let g := fun p : ℝ => (1-p)^m*f p
  have cg : Continuous g := by unfold g; fun_prop
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => 1-t^(r+1))
      (-((r+1:ℝ)*t^r)) t := by
    simpa only [Nat.cast_succ,Nat.add_sub_cancel] using
      (hasDerivAt_pow (r+1) t).const_sub (1:ℝ)
  have c : Continuous (fun t : ℝ => -((r+1:ℝ)*t^r)) := by fun_prop
  have e := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun t _ => d t) c.continuousOn cg
  rw [zero_pow (by omega : r+1 ≠ 0),one_pow,sub_zero,sub_self,intervalIntegral.integral_symm 0 1] at e
  change (∫ p in (0:ℝ)..1, g p) = _
  apply neg_injective
  rw [← e,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply,g,sub_sub_cancel,pow_add,pow_mul]
  ring

theorem supply_move (hf : Continuous f) :
    (m+2:ℝ)*supply 0 (m+1) (f ∘ move m) =
      (m+3:ℝ)*supply 0 m f := by
  rw [supply_one,supply_one,change_density (m+1) m (hf.comp (continuous_move _)),
    change_density m (m+1) hf,show (m+1)* (m+1)+m=(m+1+1)*m+(m+1) by ring]
  have eq : (∫ t in (0:ℝ)..1,
        t^((m+1+1)*m+(m+1)) * (f ∘ move m) (1-t^(m+1))) =
      ∫ t in (0:ℝ)..1, t^((m+1+1)*m+(m+1)) * f (1-t^(m+1+1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change _ * f (move m (1-t^(m+1))) = _
    rw [along m ht.1]
  rw [eq,Nat.cast_succ]
  ring

end
end Prophet58.One
