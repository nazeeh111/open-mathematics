import TileDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TimeAverage
import FlowLimits
import BallGeometry
import FaceIntegration

section

/-!
The comparison ball exists in every positive dimension. Its radius
is the reciprocal of the dimension-th root of the unit ball volume.
-/

open MeasureTheory

namespace IntegerLatticeTiles
noncomputable section

def equalRadius (k : ℕ) : ℝ :=
  ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1)).toReal)⁻¹
    ^ (((k+1 : ℕ) : ℝ)⁻¹)

theorem equalRadius_spec (k : ℕ) :
    0 < equalRadius k ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) (equalRadius k)) = 1 := by
  let V := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1)
  have hv : 0 < V.toReal := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hr : 0 < equalRadius k := Real.rpow_pos_of_pos (inv_pos.mpr hv) _
  refine ⟨hr,(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  rw [Measure.addHaar_closedBall' volume _ hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1 by simp]
  change (V.toReal⁻¹ ^ (((k+1 : ℕ) : ℝ)⁻¹)) ^ (k+1) * V.toReal = 1
  rw [Real.rpow_inv_natCast_pow (inv_nonneg.mpr hv.le) (Nat.succ_ne_zero k),
    inv_mul_cancel₀ hv.ne']

#print axioms equalRadius_spec

end
end IntegerLatticeTiles

end

section

/-!
Lower surface-area bound in the original normalization. A lower limit
is expressed by eventual lower bounds for every smaller real number.
This also covers a ratio tending to positive infinity.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace IntegerLatticeTiles

noncomputable section

variable {K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1)))} {r : ℕ → ℝ} {w R : ℝ}

def surfaceRatio (K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1))))
    (r : ℕ → ℝ) (k : ℕ) :=
  surfaceArea (K k) / surfaceArea (Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin (k+1))) (r k))

theorem ratio_from_normalized {S D v n w : ℝ} (hw : 0 ≤ w) (hn : 0 < n)
    (hp : 0 < D) (hb : D ≤ Real.sqrt (n/v))
    (hS : w / Real.sqrt v / Real.sqrt 2 ≤ S / Real.sqrt n / Real.sqrt 2) :
    w ≤ S / D := by
  have hs := (div_le_div_iff_of_pos_right (show 0 < Real.sqrt 2 by positivity)).mp hS
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left hb hw).trans
  rw [Real.sqrt_div hn.le,← mul_div_assoc,mul_comm w, mul_div_assoc]
  exact (le_div_iff₀' (by positivity : 0 < Real.sqrt n)).mp hs

theorem truncated_gap
    (hK : ∀ k, IsIntegerTile (K k) ∧ 0 < r k ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) (r k)) = volume (K k))
    (hR : 0 < R) (hw : 0 < w)
    (h : w < Real.sqrt (2 + 4 * gain (loss entropyScale) R)) :
    ∀ᶠ k in atTop, w ≤ surfaceRatio K r k := by
  obtain ⟨a,ha,htr,hs⟩ := choose_slope entropyScale_pos hw h
  obtain ⟨T,δ,hT,hδ,hm⟩ := entropyProfile_margin_of_lt hR ha htr
  have flow := tile_flow_condition K (fun k => (hK k).1) a T δ ha hT hδ hm
  filter_upwards [flow.eventually_lower hT hs] with k hk
  obtain ⟨ht,hr,he⟩ := hK k
  rw [tile_volume ht] at he
  rw [surfaceRatio,← normalizedArea_ratio]
  exact ratio_from_normalized hw.le (by positivity)
    (normalizedArea_ball_pos hr he) (normalizedArea_ball_le hr he) hk

/-- Every sequence obeys the all-scales lower bound. The integral I is
specified as a limit of ordinary integrals over finite intervals. -/
theorem surface_area_gap :
    ∃ I : ℝ, 0 < I ∧ Tendsto (gain (loss entropyScale)) atTop (𝓝 I) ∧
      Real.sqrt 2 < Real.sqrt (2 + 4*I) ∧
      ∀ (K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1)))) (r : ℕ → ℝ),
        (∀ k, IsIntegerTile (K k) ∧ 0 < r k ∧
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) (r k)) = volume (K k)) →
        ∀ w : ℝ, w < Real.sqrt (2 + 4*I) → ∀ᶠ k in atTop, w ≤ surfaceRatio K r k := by
  obtain ⟨I,hI,hl⟩ := total_gain entropyScale_pos
  refine ⟨I,hI,hl,Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hI]),?_⟩
  intro K r hK w hw
  rcases le_or_gt w 0 with hn|hp
  · exact Eventually.of_forall fun _ =>
      hn.trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hg : Tendsto (fun R => Real.sqrt (2 + 4 * gain (loss entropyScale) R)) atTop
      (𝓝 (Real.sqrt (2+4*I))) := ((hl.const_mul 4).const_add 2).sqrt
  obtain ⟨R,hR,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hg.eventually (Ioi_mem_nhds hw))).exists
  exact truncated_gap hK hR hp he

/-- Novaga and Song, Question 16 in v1 and Question 15 in v2. -/
theorem novagaSong_negative : ¬ NovagaSongQuestion16 := by
  rintro ⟨K,r,hK,hlim⟩
  obtain ⟨I,_,_,hgap,h⟩ := surface_area_gap
  obtain ⟨w,hw,hbelow⟩ := exists_between hgap
  obtain ⟨k,h₁,h₂⟩ := ((h K r hK w hbelow).and (hlim.eventually (Iio_mem_nhds hw))).exists
  exact (not_lt_of_ge h₁) h₂

/-- In the geometric formulation the comparison ball may have any
centre. Volume equality alone forces its radius to be positive. -/
theorem no_equal_volume_balls :
    ¬ ∃ (K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1))))
        (c : (k : ℕ) → EuclideanSpace ℝ (Fin (k+1))) (r : ℕ → ℝ),
      (∀ k, IsIntegerTile (K k) ∧ volume (Metric.closedBall (c k) (r k)) = volume (K k)) ∧
      Tendsto (fun k : ℕ => (Measure.hausdorffMeasure (k:ℝ) (frontier (K k))).toReal /
        (Measure.hausdorffMeasure (k:ℝ) (frontier (Metric.closedBall (c k) (r k)))).toReal)
        atTop (𝓝 (Real.sqrt 2)) := by
  rintro ⟨K,c,r,h,hl⟩
  apply novagaSong_negative
  refine ⟨K,r,?_,?_⟩
  · intro k
    have ht := (h k).1
    have he := (h k).2
    exact ⟨ht,radius_positive ht he,(ball_recenter (c k) (r k)).1.symm.trans he⟩
  · apply hl.congr'
    apply Eventually.of_forall
    intro k
    change surfaceArea (K k) / surfaceArea (Metric.closedBall (c k) (r k)) =
      surfaceArea (K k) / surfaceArea (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) (r k))
    rw [(ball_recenter (c k) (r k)).2]

#print axioms no_equal_volume_balls

#print axioms truncated_gap
#print axioms surface_area_gap
#print axioms novagaSong_negative
end

end IntegerLatticeTiles

end

section

/-!
The comparison uses a fixed ball in each dimension. Only the tiling
conditions are required of a sequence. In particular the denominator
and the equality of volumes do not have to be supplied separately.
-/

open Filter MeasureTheory
open scoped Topology

namespace IntegerLatticeTiles
noncomputable section

def comparisonBall (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k+1))) :=
  Metric.closedBall 0 (equalRadius k)

theorem comparisonBall_spec {k : ℕ} {K : Set (EuclideanSpace ℝ (Fin (k+1)))}
    (h : IsIntegerTile K) :
    volume (comparisonBall k) = volume K ∧
      0 < surfaceArea K ∧ 0 < surfaceArea (comparisonBall k) := by
  obtain ⟨hr,hv⟩ := equalRadius_spec k
  refine ⟨hv.trans (tile_volume h).symm,tile_surfaceArea_pos h,?_⟩
  have hp := normalizedArea_ball_pos hr hv
  rw [normalizedArea] at hp
  exact pos_of_mul_pos_left (by simpa [comparisonBall,div_eq_mul_inv] using hp :
    0 < surfaceArea (comparisonBall k) * (areaScale (k+1-1))⁻¹) (inv_nonneg.mpr (areaScale_pos _).le)

theorem integer_tile_gap :
    ∃ I : ℝ, 0 < I ∧ Tendsto (gain (loss entropyScale)) atTop (𝓝 I) ∧
      Real.sqrt 2 < Real.sqrt (2 + 4*I) ∧
      ∀ K : (k : ℕ) → Set (EuclideanSpace ℝ (Fin (k+1))),
        (∀ k, IsIntegerTile (K k)) →
        ∀ w : ℝ, w < Real.sqrt (2 + 4*I) →
          ∀ᶠ k in atTop, w ≤ surfaceArea (K k) / surfaceArea (comparisonBall k) := by
  obtain ⟨I,hI,hl,hs,h⟩ := surface_area_gap
  refine ⟨I,hI,hl,hs,?_⟩
  intro K hk
  exact h K equalRadius (fun k =>
    ⟨hk k,(equalRadius_spec k).1,(comparisonBall_spec (hk k)).1⟩)

#print axioms comparisonBall_spec
#print axioms integer_tile_gap

end
end IntegerLatticeTiles

end
