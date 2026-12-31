import Witness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp

/-! The exact conditioning probability and the correlation reformulation.
The event of retaining all d+2 points is a subset of a single probability
space. No conditional distribution on a null set is involved. -/

noncomputable section
open MeasureTheory
namespace Slicing.Trap
variable {d : ℕ}

theorem cross_volume (hd : 0 < d) :
    volume.real (cross d) = (2 : ℝ)^d / (d.factorial : ℝ) := by
  let : NeZero d := ⟨hd.ne'⟩
  have h := volume_sum_rpow_le (Fin d) (p := 1) (le_refl _) 1
  have hg : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  simp only [div_one, Real.rpow_one, hg, mul_one, Fintype.card_fin,
    Real.Gamma_nat_eq_factorial, ENNReal.ofReal_one, one_pow, one_mul] at h
  rw [measureReal_def, cross, h, ENNReal.toReal_ofReal (by positivity)]

theorem witness_probability (hd : 0 < d) :
    (experiment d).real (witnessed d) = 1 / ((3 : ℝ)^d * d.factorial) := by
  have hp : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [witnessed_prob, witnessMass, det_moment_cube, cross_volume hd, div_pow, one_pow]
  have hpow : (12 : ℝ)^d = (2^d)^2 * 3^d := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  rw [hpow]
  field_simp

def trapped (K : Set (Point d)) : Set (Trial d) := allIn d K ×ˢ K ×ˢ K

theorem trapped_probability (K : Set (Point d)) :
    (experiment d).real (trapped K) =
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) K) := by
  rw [trapped, experiment, firstLaw, twoMore, measureReal_prod_prod,
    measureReal_prod_prod, iid_allIn, iid_allIn, pow_add, pow_two]

theorem Body.correlation_ratio {K : Set (Point d)} (h : Body K) :
    (experiment d).real (witnessed d ∩ trapped K) /
      ((experiment d).real (witnessed d) * (experiment d).real (trapped K)) =
        Real.exp (-2 * uniformGap (K ∩ box d)) := by
  rw [div_mul_eq_div_div, trapped_probability]
  exact (congrArg (fun x : ℝ => x /
    (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d + 2) K))
    h.witnessed_trap).trans (cube_trap_ratio_exp h.measurable h.symmetric h.cube_mass_pos)

theorem correlation_iff (d : ℕ) :
    (∀ K : Set (Point d), Body K → 0 ≤ uniformGap K) ↔
    (∀ K : Set (Point d), Body K →
      (experiment d).real (witnessed d ∩ trapped K) ≤
        (experiment d).real (witnessed d) * (experiment d).real (trapped K)) := by
  rw [uniform_iff_trapping]
  refine forall_congr' fun K => forall_congr' fun h => ?_
  have hw : 0 < (experiment d).real (witnessed d) := by
    rw [witnessed_prob]
    exact witnessMass_pos d
  rw [← trapped_probability, ← h.witnessed_trap, div_le_iff₀ hw, mul_comm]
  rfl

theorem witness_test : (experiment 3).real (witnessed 3) = 1/162 := by
  rw [witness_probability (by decide : 0 < 3)]
  norm_num [Nat.factorial]

#print axioms cross_volume
#print axioms witness_probability
#print axioms trapped_probability
#print axioms Body.correlation_ratio
#print axioms correlation_iff
#print axioms witness_test
end Slicing.Trap
