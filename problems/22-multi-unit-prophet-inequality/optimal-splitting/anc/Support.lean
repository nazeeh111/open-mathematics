import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local comparison for splitting a finite measure of possible cutoffs.
The measure can have atoms. The selected set includes the boundary.
No proposition about the output of a numerical calculation is used. -/

namespace Prophet58.CutoffSplit
open MeasureTheory Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {x f : Ω → ℝ}

def top (x : Ω → ℝ) (t : ℝ) (w : Ω) : ℝ := if t ≤ x w then 1 else 0

def Allocation (g : Ω → ℝ) : Prop :=
  Measurable g ∧ ∀ w, g w ∈ Icc (0 : ℝ) 1

theorem top_ok (hx : Measurable x) (t : ℝ) : Allocation (top x t) := by
  constructor
  · exact Measurable.ite (measurableSet_le measurable_const hx) measurable_const measurable_const
  intro w
  unfold top
  split <;> simp

theorem Allocation.mul (hx : Allocation x) (hf : Allocation f) :
    Allocation (fun w => x w * f w) := by
  refine ⟨hx.1.mul hf.1, ?_⟩
  intro w
  exact ⟨mul_nonneg (hx.2 w).1 (hf.2 w).1,
    (mul_le_mul_of_nonneg_left (hf.2 w).2 (hx.2 w).1).trans (by simpa using (hx.2 w).2)⟩

theorem Allocation.finite (hf : Allocation f) : Integrable f μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hf.1.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 w).1]
  exact (hf.2 w).2

def mass (μ : Measure Ω) (f : Ω → ℝ) := ∫ w, f w ∂μ

def take (μ : Measure Ω) (x f : Ω → ℝ) := ∫ w, x w * f w ∂μ

theorem support (μ : Measure Ω) [IsFiniteMeasure μ]
    (hx : Allocation x) (hf : Allocation f) (t : ℝ) :
    take μ x f - take μ x (top x t) ≤ t * (mass μ f - mass μ (top x t)) := by
  have hg := top_ok hx.1 t
  have point : ∀ w, x w * f w - t * f w ≤ x w * top x t w - t * top x t w := by
    intro w
    unfold top
    split
    next h => linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf.2 w).2)]
    next h => linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hf.2 w).1]
  have af : Integrable (fun w => x w * f w) μ := (hx.mul hf).finite
  have ag : Integrable (fun w => x w * top x t w) μ := (hx.mul hg).finite
  have bf : Integrable (fun w => t * f w) μ := hf.finite.const_mul t
  have bg : Integrable (fun w => t * top x t w) μ := hg.finite.const_mul t
  have h := integral_mono (af.sub bf) (ag.sub bg) point
  simp only [Pi.sub_apply] at h
  rw [integral_sub af bf, integral_sub ag bg, integral_const_mul, integral_const_mul] at h
  unfold mass take
  linarith only [h]

theorem optimal (μ : Measure Ω) [IsFiniteMeasure μ]
    (hx : Allocation x) (hf : Allocation f) (t : ℝ)
    (same : mass μ f = mass μ (top x t)) :
    take μ x f ≤ take μ x (top x t) := by
  have h := support μ hx hf t
  rw [same, sub_self, mul_zero] at h
  exact sub_nonpos.mp h

/-- The two continuation prices give a common affine lower bound,
including when the competing state is clipped. -/
theorem propagate (μ : Measure Ω) [IsFiniteMeasure μ]
    (hx : Allocation x) (hf : Allocation f)
    {t a b s s' d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (atBase : mass μ (top x t) = s - d)
    (atOther : mass μ f = max 0 (s' - d)) :
    let u := mass μ f - mass μ (top x t)
    let v := take μ x f - take μ x (top x t)
    (t*a + (1-t)*b)*(s'-s) ≤ a*v + b*(u-v) := by
  dsimp only
  have hp := add_nonneg (mul_nonneg ht.1 ha)
    (mul_nonneg (sub_nonneg.mpr ht.2) (ha.trans hab))
  have hu : s'-s ≤ mass μ f - mass μ (top x t) := by
    rw [atBase, atOther]
    linarith only [le_max_right (0 : ℝ) (s'-d)]
  linarith only [mul_le_mul_of_nonneg_left hu hp,
    mul_le_mul_of_nonneg_left (support μ hx hf t) (sub_nonneg.mpr hab)]

/-- At the pooled success probability, the pending row of the beta
split already has greater selection mass than proportional splitting.
Here b = (M-1)η/M, v = z^(M-1) and 0 < z < 1. -/
theorem pending_above {α b v z : ℝ} (ha : 0 < α) (hb : 0 < b)
    (hv : 0 < v) (hz : z < 1) :
    (v * (α + b*z)) * (α/(α+b)) < α*v := by
  rw [← mul_div_assoc, div_lt_iff₀ (add_pos ha hb)]
  linarith only [mul_pos (mul_pos (mul_pos ha hv) hb) (sub_pos.mpr hz)]

/-- At one slot and one pass the part varying with the split consists
of the two immediate rewards less the cost of the pending rejection. -/
def meanReward (u w α q A : ℝ) :=
  min A (u*q) + min (α-A) (w*q) - (u-A)*q

theorem mean_loss {u w α q A B : ℝ} (pool : α = (u+w)*q)
    (above : u*q ≤ A) (move : A < B) (small : q < 1) :
    meanReward u w α q B - meanReward u w α q A = -(1-q)*(B-A) ∧
    meanReward u w α q B < meanReward u w α q A := by
  have lo : α-A ≤ w*q := by linarith only [pool, above]
  have hi : α-B ≤ w*q := by linarith only [lo, move]
  have h : meanReward u w α q B - meanReward u w α q A = -(1-q)*(B-A) := by
    unfold meanReward
    rw [min_eq_right (above.trans move.le), min_eq_left hi,
      min_eq_right above, min_eq_left lo]
    ring
  refine ⟨h, sub_neg.mp ?_⟩
  rw [h]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr small)) (sub_pos.mpr move)

end
end Prophet58.CutoffSplit

#print axioms Prophet58.CutoffSplit.top_ok
#print axioms Prophet58.CutoffSplit.Allocation.mul
#print axioms Prophet58.CutoffSplit.Allocation.finite
#print axioms Prophet58.CutoffSplit.support
#print axioms Prophet58.CutoffSplit.optimal
#print axioms Prophet58.CutoffSplit.propagate
#print axioms Prophet58.CutoffSplit.pending_above
#print axioms Prophet58.CutoffSplit.mean_loss
