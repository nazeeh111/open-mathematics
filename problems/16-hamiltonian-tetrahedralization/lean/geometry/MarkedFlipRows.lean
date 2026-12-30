import MarkedFlipShape
import MarkedFlipSurface

/-!
A halfspace description of the mixed example, checked directly from
the seven input points. Rows 0,1,2 support the far surface. The six
remaining rows contain p. The reverse inclusion uses four explicit
coordinate decompositions, valid throughout real three-space.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed

def normal : Fin 9 → Space →ₗ[ℝ] ℝ :=
  ![score 1 1 1, score 1 1 (2/3), score (7/8) 1 1,
    score 0 (-1) 0, score 0 (-3) (-2), score (-3) 0 (-2),
    score (-13) 0 (-8), score (-1) (-8) 0, score (-15) (-8) (-8)]

def level : Fin 9 → ℝ := ![1,1,1,0,0,0,0,0,0]

theorem score_apply (i j k : ℝ) (x : Space) :
    score i j k x = i * x 0 + j * x 1 + k * x 2 := rfl

set_option maxHeartbeats 600000 in
private theorem upper (i : Fin 9) : ∀ x ∈ region, normal i x ≤ level i := by
  fin_cases i
  · change ∀ x ∈ region, score 1 1 1 x ≤ 1
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score 1 1 (2/3) x ≤ 1
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score (7/8) 1 1 x ≤ 1
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score 0 (-1) 0 x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score 0 (-3) (-2) x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score (-3) 0 (-2) x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score (-13) 0 (-8) x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score (-1) (-8) 0 x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]
  · change ∀ x ∈ region, score (-15) (-8) (-8) x ≤ 0
    apply on_region
    norm_num [p,a,b,c,r,s,t,score_eval]

/-- Normalized inequalities in the original coordinates. -/
structure Bounds (x : Space) : Prop where
  abc : x 0 + x 1 + x 2 ≤ 1
  abr : x 0 + x 1 + 2/3 * x 2 ≤ 1
  bcst : 7/8 * x 0 + x 1 + x 2 ≤ 1
  acp : 0 ≤ x 1
  apr : 0 ≤ x 1 + 2/3 * x 2
  bpr : 0 ≤ x 0 + 2/3 * x 2
  bpt : 0 ≤ 13 * x 0 + 8 * x 2
  cps : 0 ≤ x 0 / 8 + x 1
  pst : 0 ≤ 15/8 * x 0 + x 1 + x 2

theorem bounds {x : Space} (h : ∀ i, normal i x ≤ level i) : Bounds x := by
  have h0 : score 1 1 1 x ≤ 1 := h 0
  have h1 : score 1 1 (2/3) x ≤ 1 := h 1
  have h2 : score (7/8) 1 1 x ≤ 1 := h 2
  have h3 : score 0 (-1) 0 x ≤ 0 := h 3
  have h4 : score 0 (-3) (-2) x ≤ 0 := h 4
  have h5 : score (-3) 0 (-2) x ≤ 0 := h 5
  have h6 : score (-13) 0 (-8) x ≤ 0 := h 6
  have h7 : score (-1) (-8) 0 x ≤ 0 := h 7
  have h8 : score (-15) (-8) (-8) x ≤ 0 := h 8
  simp only [score_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  constructor
  · linarith only [h0]
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h5]
  · linarith only [h6]
  · linarith only [h7]
  · linarith only [h8]

theorem abc_coordinates (x : Space) : x 0 • a + x 1 • b + x 2 • c = x := by
  funext i
  fin_cases i <;> simp [a,b,c,Pi.smul_apply,smul_eq_mul]

theorem abr_coordinates (x : Space) :
    (x 0 + 2/3 * x 2) • a + (x 1 + 2/3 * x 2) • b + (-(2/3) * x 2) • r = x := by
  funext i
  fin_cases i <;> simp [a,b,r,Pi.smul_apply,smul_eq_mul]
  ring

theorem bsc_coordinates (x : Space) :
    (x 0 / 8 + x 1) • b + (-x 0) • s + (7/4 * x 0 + x 2) • c = x := by
  funext i
  fin_cases i <;> simp [b,s,c,Pi.smul_apply,smul_eq_mul] <;> ring

theorem bst_coordinates (x : Space) :
    (15/8 * x 0 + x 1 + x 2) • b + (13*x 0 + 8*x 2) • s + (-14*x 0 - 8*x 2) • t = x := by
  funext i
  fin_cases i <;> simp [b,s,t,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem region_combo {u v w x : Space} {α β γ : ℝ}
    (hu : u ∈ region) (hv : v ∈ region) (hw : w ∈ region)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (le : α+β+γ ≤ 1)
    (eq : α • u + β • v + γ • w = x) : x ∈ convexHull ℝ (region : Set Space) := by
  apply mem_convexHull_of_exists_fintype ![1-(α+β+γ),α,β,γ] ![p,u,v,w]
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr le
    · exact ha
    · exact hb
    · exact hc
  · simp [Fin.sum_univ_succ,add_assoc]
  · intro i
    fin_cases i
    · exact show p ∈ region by simp [region]
    · exact hu
    · exact hv
    · exact hw
  · simpa [p,Fin.sum_univ_succ,add_assoc] using eq

/-- The x-coordinate selects the side of the common triangle. The
remaining sign selects one of the two bases on that side. -/
theorem region_of_bounds {x : Space} (h : Bounds x) :
    x ∈ convexHull ℝ (region : Set Space) := by
  rcases le_total 0 (x 0) with hx | hx
  · rcases le_total 0 (x 2) with hz | hz
    · exact region_combo (by simp [region]) (by simp [region]) (by simp [region])
        hx h.acp hz h.abc (abc_coordinates x)
    · refine region_combo (by simp [region]) (by simp [region]) (by simp [region])
        h.bpr h.apr ?_ ?_ (abr_coordinates x)
      · linarith only [hz]
      · linarith only [h.abr]
  · rcases le_total 0 (7/4 * x 0 + x 2) with hz | hz
    · refine region_combo (by simp [region]) (by simp [region]) (by simp [region])
        h.cps (neg_nonneg.mpr hx) hz ?_ (bsc_coordinates x)
      linarith only [h.bcst]
    · refine region_combo (by simp [region]) (by simp [region]) (by simp [region])
        h.pst h.bpt ?_ ?_ (bst_coordinates x)
      · linarith only [hz]
      · linarith only [h.bcst]

def rows : HullRows region (Fin 9) where
  h := normal
  b := level
  describes := by
    intro x
    constructor
    · intro hx i
      exact convexHull_min (show (region : Set Space) ⊆ {v | normal i v ≤ level i} from upper i)
        (convex_halfSpace_le (normal i).isLinear (level i)) hx
    · intro h
      exact region_of_bounds (bounds h)

#print axioms rows

end PolytopeGeometry.MarkedFlip.Check.Mixed
