import Pointwise
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Spatial differentiation on the actual conditional density. The input
integration region is compact. A joint continuous derivative on a closed
parameter interval therefore provides the required integrable bound.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

theorem tile_parametric (h : IsIntegerTile K)
    {F G : ℝ → (Fin n → ℝ) → ℝ}
    (c : ∀ s, Continuous (F s))
    (cg : Continuous (fun z : ℝ × (Fin n → ℝ) => G z.1 z.2))
    (diff : ∀ x s, HasDerivAt (fun u => F u x) (G s x) s) (s : ℝ) :
    HasDerivAt (fun r => ∫ x in coordinates K, F r x)
      (∫ x in coordinates K, G s x) s := by
  have hc := coordinates_compact h
  have hs := (isCompact_closedBall s 1).prod hc
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn cg.continuousOn
  have cgs : Continuous (G s) :=
    cg.comp (continuous_const.prodMk continuous_id)
  have hm : IntegrableOn (fun _ => M) (coordinates K) volume :=
    continuous_const.continuousOn.integrableOn_compact hc
  have hb : ∀ᵐ x ∂volume.restrict (coordinates K),
      ∀ u ∈ Metric.ball s 1, ‖G u x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    intro u hu
    exact hM (u,x) ⟨Metric.ball_subset_closedBall hu, hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M) zero_lt_one
    (Eventually.of_forall fun r => (c r).aestronglyMeasurable)
    ((c s).continuousOn.integrableOn_compact hc) cgs.aestronglyMeasurable hb hm
    (Eventually.of_forall fun x u _ => diff x u)).2

def slide (y : Fin n → ℝ) (i : Fin n) (s : ℝ) (j : Fin n) :=
  if j = i then y j + s else y j

@[simp] theorem slide_zero (y : Fin n → ℝ) (i : Fin n) : slide y i 0 = y := by
  funext j
  simp [slide]

@[simp] theorem slide_coord (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    slide y i s i = y i + s := by simp [slide]

theorem distance_slide (y x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    distanceSq (slide y i s) x =
      distanceSq y x - (x i - y i)^2 + (x i - y i - s)^2 := by
  unfold distanceSq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (x j - y j)^2) (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, (x j - slide y i s j)^2 =
      ∑ j ∈ Finset.univ.erase i, (x j - y j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [slide, (Finset.mem_erase.mp hj).1]
  rw [e, slide_coord]
  ring

theorem weight_slide_deriv (y x : Fin n → ℝ) (i : Fin n) (s t : ℝ) :
    HasDerivAt (fun u => weight t (slide y i u) x)
      (weight t (slide y i s) x * ((x i - slide y i s i) / t)) s := by
  simp only [weight_eq, distance_slide, slide_coord]
  have ha := ((hasDerivAt_id' s).const_sub (x i - y i)).pow 2
  have hb := (((ha.const_add (distanceSq y x - (x i - y i)^2)).neg).div_const (2*t)).exp
  convert hb using 1
  ring

theorem weighted_slide_deriv (h : IsIntegerTile K)
    (t : ℝ) (y : Fin n → ℝ) (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ x in coordinates K, weight t (slide y i u) x * f x)
      (∫ x in coordinates K, weight t (slide y i s) x *
        ((x i - slide y i s i)/t) * f x) s := by
  apply tile_parametric h
    (G := fun r x => weight t (slide y i r) x * ((x i - slide y i r i)/t) * f x)
  · exact fun u => (weight_continuous _ _).mul hf
  · simp only [weight_eq, distance_slide, slide_coord]
    have cd := (distanceSq_continuous y).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × (Fin n → ℝ) → _))
    unfold Function.comp at cd
    apply Continuous.mul _ (hf.comp continuous_snd)
    fun_prop
  · exact fun x r => (weight_slide_deriv y x i r t).mul_const (f x)

end

end IntegerLatticeTiles
