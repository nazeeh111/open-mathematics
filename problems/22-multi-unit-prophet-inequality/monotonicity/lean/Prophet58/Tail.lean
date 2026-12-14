import Prophet58.Force

/-!
The beta-tail equality that determines the cutoff.
The two budgets in this namespace are indexed as k+1 and m+2.
-/

namespace Prophet58.Calibration
noncomputable section
open Set MeasureTheory Filter Topology

variable {k m : ℕ} (C : Calibration k m)

theorem forced_mass : deficit C.t = val (k+1) (k+m+3) * aggregate k m (weight C.p) := by
  let r := val (k+1) (k+m+3)
  have u (n : ℕ) :
      r * aggregate k m (ramp C.p 0 n) ≤ deficit C.t ∧
      deficit C.t ≤ r * aggregate k m (ramp C.p 1 n) := by
    have h := sandwich C.schedule n
    rw [C.pool _ (continuous_ramp _ _ _),C.pool id continuous_id,
      C.pool _ (continuous_ramp _ _ _),Nat.cast_succ] at h
    have h₁ := aggregate_id k m
    change aggregate k m id = _ at h₁
    rw [h₁] at h
    rw [C.exact_deficit]
    unfold r
    constructor <;> linarith only [h.1,h.2]
  exact le_antisymm (ge_of_tendsto' ((aggregate_limit C.p 1 k m).const_mul r)
    (fun n => (u n).2)) (le_of_tendsto' ((aggregate_limit C.p 0 k m).const_mul r)
    (fun n => (u n).1))

def betaTail (k m : ℕ) (p : ℝ) :=
  Beta.norm k m * ∫ x in p..(1:ℝ), Beta.dens k m x

theorem weight_integral (k m : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    aggregate k m (weight p) = ((m:ℝ)+2)*betaTail k (m+2) p := by
  have he : (fun x => Beta.dens k (m+1) x * weight p x) =
      (Ioi p).indicator (Beta.dens k (m+2)) := by
    funext x
    by_cases hx : p < x
    · simp only [weight,if_pos hx,indicator_of_mem (mem_Ioi.mpr hx),
        Beta.dens,pow_succ _ (m+1)]
      ring
    · simp [weight,hx]
  have hs : Ioi p ∩ Ioc 0 1 = Ioc p 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hp.1.trans_lt h.1,h.2⟩
  have h := Beta.coefficient k (m+1)
  push_cast at h
  unfold aggregate betaTail
  rw [he,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hp.2,
    integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hs]
  rw [show ((k:ℝ)+m+3)* (Beta.norm k (m+1) * (∫ x in Ioc p 1, Beta.dens k (m+2) x)) =
    (Beta.norm k (m+2)*(m+2:ℝ)) * (∫ x in Ioc p 1, Beta.dens k (m+2) x) by
      rw [show (m:ℝ)+2=(m:ℝ)+1+1 by ring,h]; ring]
  ring

theorem tail_identity : ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) =
    ((m:ℝ)+2)*val (k+1) (k+m+3) * betaTail k (m+2) C.p := by
  rw [← C.exact_deficit,C.forced_mass,weight_integral k m (p := C.p)
    ⟨C.support.1.le,C.support.2.le⟩]
  ring

end
end Prophet58.Calibration
