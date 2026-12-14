import Prophet58.BetaLog

/-!
Evaluation of the entropy term by beta integrals. Only integer
parameters occur. The centering is at the logarithm of each quota.
-/

namespace Prophet58.Beta
noncomputable section
open Real MeasureTheory Set

def flank (p x : ℝ) := x * (log x - log p)
def evalSide (k m : ℕ) (p : ℝ) :=
  ∫ x in (0:ℝ)..1, dens k m x * flank p x

theorem flank_cont (p : ℝ) : Continuous (flank p) := by
  unfold flank
  simp only [mul_sub]
  exact continuous_mul_log.sub (continuous_id'.mul continuous_const)

theorem side_int (k m : ℕ) (p : ℝ) : evalSide k m p =
    logMass k m - mass (k+1) m * log p := by
  have e : (fun x => dens k m x * flank p x) = fun x =>
      logWeight k m x - dens (k+1) m x * log p := by
    funext x
    unfold logWeight flank dens
    rw [pow_succ]
    ring
  rw [evalSide,e,intervalIntegral.integral_sub
    ((log_cont k m).intervalIntegrable 0 1)
    (((Threshold.dens_cont (k+1) m).mul continuous_const).intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const]
  rfl

theorem side_mean (k m : ℕ) (p : ℝ) :
    ((k:ℝ)+m+2)*norm k m*evalSide k m p =
      (k+1:ℝ)*(harmonic (k+1)-harmonic (k+m+2)-log p) := by
  rw [side_int,← left_coeff,mul_comm (norm _ _) _,mul_assoc,mul_sub,log_mean,
    ← mul_assoc (norm (k+1) m) _ _,normalized,one_mul]

theorem mirror_mean (k m : ℕ) (p : ℝ) :
    ((k:ℝ)+m+2)*norm k m*(∫ x in (0:ℝ)..1, dens k m x * flank p (1-x)) =
      (m+1:ℝ)*(harmonic (m+1)-harmonic (k+m+2)-log p) := by
  have eq (x : ℝ) : dens k m x * flank p (1-x) =
      (fun z => dens m k z * flank p z) (1-x) := by
    simp only [dens,sub_sub_cancel]
    ring
  have h := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := 1) (fun x => dens m k x * flank p x) 1
  simp only [sub_self,sub_zero] at h
  simp_rw [eq]
  rw [h,add_comm (k:ℝ) m,norm_flip,add_comm k m]
  exact side_mean m k p

def centered (n : ℕ) := harmonic n - log n

theorem entropy_formula (k m : ℕ) :
    Threshold.supply k m (phi (((k:ℝ)+1)/(k+m+2:ℝ))) =
    ((k:ℝ)+1)*(centered (k+1)-centered (k+m+2)) +
    ((m:ℝ)+1)*(centered (m+1)-centered (k+m+2)) := by
  let a := ((k:ℝ)+1)/(k+m+2:ℝ)
  let b := ((m:ℝ)+1)/(k+m+2:ℝ)
  have e : 1-a=b := by
    unfold a b
    field_simp
    ring
  have c : Continuous (fun x => flank b (1-x)) :=
    (flank_cont b).comp (continuous_const.sub continuous_id')
  have v : phi a = flank a + (fun x => flank b (1-x)) := by
    funext x
    simp only [phi,Pi.add_apply,flank,e]
  change Threshold.supply k m (phi a) = _
  rw [v,Threshold.supply_add k m (flank_cont a) c]
  rw [Threshold.supply,Threshold.supply,← mul_assoc,← mul_assoc]
  change _ * _ * evalSide k m a + _ = _
  rw [side_mean,mirror_mean]
  unfold a b centered
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  push_cast
  ring

theorem entropy (k m : ℕ) :
    info k m =
      ((k:ℝ)+1)*(centered (k+1)-centered (k+m+3)) +
      ((m:ℝ)+2)*(centered (m+2)-centered (k+m+3)) := by
  have h := entropy_formula k (m+1)
  rw [Threshold.supplied,show k+(m+1)+2=k+m+3 by omega] at h
  push_cast at h
  rw [show (k:ℝ)+(m+1)+2=k+m+3 by ring,show (m:ℝ)+1+1=m+2 by ring] at h
  exact h

end
end Prophet58.Beta
