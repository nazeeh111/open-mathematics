import Prophet58.Supply

/-! Central moments of the actual pooled measure. Integrating a
polynomial derivative avoids any approximation to a gamma law. -/
namespace Prophet58.Heat
noncomputable section
open MeasureTheory Set

def central (k m : ℕ) (a : ℝ) (i : ℕ) :=
  aggregate k m (fun x => (x-a)^i)

variable {k m i : ℕ} {a N : ℝ}

theorem central_zero (k m : ℕ) (a : ℝ) :
    central k m a 0 = (k:ℝ)+m+3 := by
  simp only [central,pow_zero,← Threshold.supplied,Threshold.unit_mass]
  push_cast
  ring

theorem central_one (h : ((k:ℝ)+m+3)*a=k+1) : central k m a 1 = 0 := by
  have e : (fun x : ℝ => (x-a)^1) = (fun x : ℝ => x) + (fun _ => -a) := by
    ext
    simp [sub_eq_add_neg]
  rw [central,e,← Threshold.supplied,Threshold.supply_add _ _
    (show Continuous (fun x : ℝ => x) from continuous_id) continuous_const,
    Threshold.supplied,aggregate_id,Threshold.supply_const]
  push_cast
  linarith only [h]

def product (k m : ℕ) (a : ℝ) (i : ℕ) (x : ℝ) :=
  Beta.dens (k+1) (m+2) x*(x-a)^(i+1)

theorem product_d (hN : N=(k:ℝ)+m+3) (h : N*a=k+1) (i : ℕ) (x : ℝ) :
    HasDerivAt (product k m a i)
    (((i:ℝ)+1)*a*(1-a)*(Beta.dens k (m+1) x*(x-a)^i) +
     ((i:ℝ)+1)*(1-2*a)*(Beta.dens k (m+1) x*(x-a)^(i+1)) -
     (N+(i+1:ℝ))*(Beta.dens k (m+1) x*(x-a)^(i+2))) x := by
  have g : Beta.dens (k+1) (m+2) x = Beta.dens k (m+1) x*x*(1-x) := by
    rw [Beta.dens,Beta.dens,pow_succ x k,pow_succ _ (m+1)]
    ring
  have d : HasDerivAt (Beta.dens (k+1) (m+2))
      ((k+1-N*x)*Beta.dens k (m+1) x) x := by
    apply (Beta.mass_deriv k (m+1) x).congr_deriv
    rw [Beta.dens,Beta.dens,pow_succ _ (m+1),hN]
    push_cast
    ring
  rw [← h] at d
  apply (d.mul (((hasDerivAt_id' x).sub_const a).pow (i+1))).congr_deriv
  simp only [Nat.succ_sub_one,Nat.cast_succ,g]
  rw [pow_succ _ (i+1),pow_succ _ i]
  ring

theorem central_step (hN : N=(k:ℝ)+m+3) (h : N*a=k+1) (i : ℕ) :
    (N+(i+1:ℝ))*central k m a (i+2) =
      (i+1:ℝ)*(a*(1-a)*central k m a i+(1-2*a)*central k m a (i+1)) := by
  let D := fun n : ℕ => fun x : ℝ => Beta.dens k (m+1) x*(x-a)^n
  let A := ((i:ℝ)+1)*a*(1-a)
  let B := ((i:ℝ)+1)*(1-2*a)
  let C := N+(i+1:ℝ)
  have f (n : ℕ) (z : ℝ) :
      IntervalIntegrable (fun x => z*D n x) volume 0 1 := by
    have c : Continuous (fun x => z*D n x) := by unfold D Beta.dens;fun_prop
    exact c.intervalIntegrable _ _
  have u : (∫ x in (0:ℝ)..1, A*D i x+B*D (i+1) x-C*D (i+2) x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := product k m a i)
      (fun x _ => product_d hN h i x) (((f _ _).add (f _ _)).sub (f _ _))]
    simp [product,Beta.dens]
  rw [intervalIntegral.integral_sub ((f _ _).add (f _ _)) (f _ _),
    intervalIntegral.integral_add (f _ _) (f _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at u
  unfold central aggregate
  unfold A B C D at u
  linarith only [congrArg (fun v : ℝ => ((k:ℝ)+m+3)*Beta.norm k (m+1)*v) u]

end
end Prophet58.Heat
