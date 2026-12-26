import Prophet58.BoundaryGeomPut
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Identification of the affine envelope with a geometric expectation.
Each family of weights has total mass one and the increments have mean zero. -/
namespace Prophet58.Geom
noncomputable section
open Filter Topology

def mass (q : ℝ) (i : ℕ) := (1-q)*q^i
def jump (q : ℝ) (i : ℕ) := q-i*(1-q)

variable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

theorem mass_nn (n : ℕ) : 0 ≤ mass q n :=
  mul_nonneg (sub_nonneg.mpr hu.le) (pow_nonneg hq n)

theorem mass_one : HasSum (mass q) 1 := by
  have a := (hasSum_geometric_of_lt_one hq hu).mul_left (1-q)
  simpa only [mass,mul_inv_cancel₀ (sub_pos.mpr hu).ne'] using a

theorem mean_zero : HasSum (fun i => mass q i*jump q i) 0 := by
  have a := (mass_one hq hu).mul_right q
  have n : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hq] using hu
  have b := (hasSum_coe_mul_geometric_of_norm_lt_one n).mul_left ((1-q)^2)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr hu).ne')] at b
  have e := a.sub b
  rw [one_mul,sub_self] at e
  convert e using 1
  funext i
  simp only [mass,jump]
  ring

private theorem residual (z : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, mass q i*max 0 (z-jump q i) =
    put q z - q^n*put q (z+n*(1-q)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.cast_succ]
    have a := congrArg (fun x : ℝ => q^n*x) (recursion hq hu (z+n*(1-q)))
    dsimp only at a
    rw [show z+((n:ℝ)+1)*(1-q) = z+n*(1-q)+(1-q) by ring,
      show z-jump q n = z+n*(1-q)-q by unfold jump;ring]
    unfold mass
    linarith only [a]

theorem geometric_put (z : ℝ) :
    HasSum (fun i => mass q i*max 0 (z-jump q i)) (put q z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (mass_nn hq hu i)
    (le_max_left _ _))]
  have decay : Tendsto (fun n : ℕ => q^n*put q (z+n*(1-q))) atTop (𝓝 0) := by
    have large := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const (max q z)
    have small := (tendsto_self_mul_const_pow_of_lt_one hq hu).mul_const (1-q)
    have bound := large.add small
    rw [zero_mul,zero_mul,add_zero] at bound
    refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hq n) (put_nonneg hq hu _))
      (fun n => ?_) bound
    have h : max q (z+n*(1-q)) ≤ max q z+n*(1-q) := by
      apply max_le
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu.le)))
      exact add_le_add (le_max_right _ _) le_rfl
    apply (mul_le_mul_of_nonneg_left ((put_bound hq hu _).trans h)
      (pow_nonneg hq n)).trans
    exact le_of_eq (by ring)
  simp_rw [residual hq hu]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=put q z)).sub decay

end
end Prophet58.Geom
