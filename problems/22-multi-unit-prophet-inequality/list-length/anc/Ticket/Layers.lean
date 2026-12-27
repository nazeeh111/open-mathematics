import Ticket.Mesh

/-! Integrate the interpolated kernel against the beta measure on one axis
and the reward levels on the other axis. -/
namespace Prophet58.Ticket
noncomputable section
open Set MeasureTheory Filter Function Threshold
set_option maxHeartbeats 1000000

variable (L : Law) (n k m : ℕ)

def probe (p z : ℝ) := interp n (freq L z) (max p 0)
def lowerCurve (p : ℝ) := ∫ z, probe L n p z ∂heights

theorem lower_cont : Continuous (lowerCurve L n) := by
  exact continuous_of_dominated (F := probe L n)
    (fun _ => (compose n (freq_meas L) measurable_const).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ =>
      interp_le n (freq_range L _) (le_max_right _ _))
    (freq_int L) (Eventually.of_forall fun z =>
      (interp_cont n (freq L z)).comp (continuous_id.max continuous_const))

theorem lower_eq {p : ℝ} (hp : p ∈ unit) :
    lowerCurve L n p =
      (1-frac n p)*integrated L (x n (cell n p)) +
      frac n p*integrated L (x n (cell n p+1)) := by
  have f := (part_int L (x n (cell n p))).const_mul (1-frac n p)
  have g := (part_int L (x n (cell n p+1))).const_mul (frac n p)
  rw [lowerCurve,integrated,integrated,← integral_const_mul,← integral_const_mul,← integral_add f g]
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro z
  have a := (x_range n ((index n p).trans (Nat.le_succ n))).1
  have b := (x_range n (Nat.succ_le_succ (index n p))).1
  rw [probe,max_eq_left hp.1,symmetric n (freq_range L z) hp]
  simp only [interp,portion,max_eq_left a,max_eq_left b,min_comm]

theorem curve_mass (q : ℝ) :
    supply k m (interp n q) =
      (1-frac n q)*Beta.capped (x n (cell n q)) (k+m+2) (k+1) +
      frac n q*Beta.capped (x n (cell n q+1)) (k+m+2) (k+1) := by
  let f := fun u => min u (x n (cell n q))
  let g := fun u => min u (x n (cell n q+1))
  have a : Continuous ((1-frac n q) • f) := continuous_const.mul
    (continuous_id.min continuous_const)
  have b : Continuous ((frac n q) • g) := continuous_const.mul
    (continuous_id.min continuous_const)
  change supply k m ((1-frac n q) • f + frac n q • g) = _
  rw [supply_add k m a b,supply_mul,supply_mul]
  unfold f g
  rw [capped_mass k m (x_range n ((index n q).trans (Nat.le_succ n))),
      capped_mass k m (x_range n (Nat.succ_le_succ (index n q)))]

theorem lift_count {c : ℝ}
    (test : ∀ q ∈ unit, c * Beta.capped q (k+m+2) (k+1) ≤ supply k m (interp n q)) :
    c * prophet L (k+m+2) (k+1) ≤ supply k m (lowerCurve L n) := by
  let G := fun p z => Beta.dens k m p * probe L n p z
  have h1 : Integrable (fun p => ‖Beta.dens k m p‖) (volume.restrict (Ioc 0 1)) :=
    (dens_cont k m).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : Integrable (uncurry G) ((volume.restrict (Ioc 0 1)).prod heights) := by
    apply (h1.mul_prod (freq_int L)).mono'
    · have hf : Measurable (uncurry G) :=
        ((dens_cont k m).measurable.comp measurable_fst).mul
          (compose n ((freq_meas L).comp measurable_snd) (measurable_fst.max measurable_const))
      exact hf.aestronglyMeasurable
    · refine Eventually.of_forall ?_
      intro z
      dsimp only [uncurry,G,probe]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (interp_le n (freq_range L _) (le_max_right _ _)) (norm_nonneg _)
  have he (p : ℝ) :
      Beta.dens k m p * lowerCurve L n p = ∫ z, G p z ∂heights :=
    (integral_const_mul _ _).symm
  simp only [supply,intervalIntegral.integral_of_le zero_le_one,he]
  rw [integral_integral_swap h,← integral_const_mul,← integral_const_mul,
    prophet,← integral_const_mul]
  refine integral_mono ((prophet_integrable L _ _).const_mul c)
    ((h.integral_prod_right.const_mul (Beta.norm k m)).const_mul ((k:ℝ)+m+2)) ?_
  intro z
  refine (test _ (freq_range L z)).trans_eq ?_
  rw [supply,intervalIntegral.integral_of_le zero_le_one]
  refine congrArg (fun v => ((k:ℝ)+m+2)*(Beta.norm k m * v)) ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro p hp
  simp only [G,probe,max_eq_left hp.1.le]

end
end Prophet58.Ticket
