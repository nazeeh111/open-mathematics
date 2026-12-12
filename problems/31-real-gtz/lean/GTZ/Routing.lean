import GTZ
import GTZ.Reindex

/-! Link the 20 labelled minors of an arbitrary graph to the local calculation. -/
noncomputable section
open Matrix
namespace GTZ

def signed (X : Mat) (t : Index) : ℝ :=
  if t.val < 10 then
    if t.val % 10 = 0 then 1 else X (row t) (col t)
  else
    if t.val % 10 = 0 then X.det
    else (X.updateRow (row t) ((1 : Mat) (col t))).det

def squares (p : Vector20) (t : Index) := p t ^ 2

theorem exchange_bottom (W : Rows) (π : Split) (i j : Fin 3) :
    bottomRows W (exchange π i j) = (bottomRows W π).updateRow i (topRows W π j) :=
  Matrix.ext fun k l =>
    if h : k = i then by
      simp [topRows, bottomRows, exchange, updateRow_apply, Equiv.swap_apply_def, h]
    else by simp [topRows, bottomRows, exchange, updateRow_apply, Equiv.swap_apply_def, h]

theorem block_det (π : Split) (X : Mat) (t : Index) :
    (topRows (graph π X) (choose π t)).det = signed X t :=
  let i := row t
  let j := col t
  have row_det : ((1 : Mat).updateRow j (X i)).det = X i j := by
    simpa only [← vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one] using
      det_updateRow_sum (1 : Mat) j (X i)
  have plain : topRows (graph π X) (choose π t) =
      if t.val < 10 then topRows (graph π X) ((swapLabel t).trans π)
      else bottomRows (graph π X) ((swapLabel t).trans π) :=
    if h : t.val < 10 then by simp only [choose, labelPerm, if_pos h]
    else by simp only [choose, labelPerm, if_neg h]; rfl
  if h : t.val < 10 then
    if g : t.val%10 = 0 then by
      have e : (swapLabel t).trans π = π := by simp only [swapLabel, if_pos g]; rfl
      simp only [plain, if_pos h, e, top_graph, det_one, signed, if_pos g]
    else
      have e : (swapLabel t).trans π = exchange π i j := by
        simp only [swapLabel, if_neg g, exchange, i, j]
      by simp only [plain, if_pos h, signed, if_neg g, e, exchange_top, top_graph, bottom_graph, row_det, i, j]
  else
    if g : t.val%10 = 0 then by
      have e : (swapLabel t).trans π = π := by simp only [swapLabel, if_pos g]; rfl
      simp only [plain, if_neg h, e, bottom_graph, signed, if_pos g]
    else
      have e : (swapLabel t).trans π = exchange π i j := by
        simp only [swapLabel, if_neg g, exchange, i, j]
      by simp only [plain, if_neg h, signed, if_neg g, e, exchange_bottom, top_graph, bottom_graph, i, j]

set_option maxHeartbeats 4000000 in
theorem signed_coordinates (X : Mat) : Coordinates (signed X) where
  one := rfl
  c11 :=
    show (X.updateRow 0 ((1 : Mat) 0)).det = X 1 1 * X 2 2 - X 1 2 * X 2 1 from by
      simp [det_fin_three, updateRow_apply, one_apply]
  c12 :=
    show (X.updateRow 0 ((1 : Mat) 1)).det = X 1 2 * X 2 0 - X 1 0 * X 2 2 from by
      simp [det_fin_three, updateRow_apply, one_apply]
      ring
  c13 :=
    show (X.updateRow 0 ((1 : Mat) 2)).det = X 1 0 * X 2 1 - X 1 1 * X 2 0 from by
      simp [det_fin_three, updateRow_apply, one_apply]
  c21 :=
    show (X.updateRow 1 ((1 : Mat) 0)).det = X 0 2 * X 2 1 - X 0 1 * X 2 2 from by
      simp [det_fin_three, updateRow_apply, one_apply]
      ring
  c22 :=
    show (X.updateRow 1 ((1 : Mat) 1)).det = X 0 0 * X 2 2 - X 0 2 * X 2 0 from by
      simp [det_fin_three, updateRow_apply, one_apply]
  c23 :=
    show (X.updateRow 1 ((1 : Mat) 2)).det = X 0 1 * X 2 0 - X 0 0 * X 2 1 from by
      simp [det_fin_three, updateRow_apply, one_apply]
      ring
  c31 :=
    show (X.updateRow 2 ((1 : Mat) 0)).det = X 0 1 * X 1 2 - X 0 2 * X 1 1 from by
      simp [det_fin_three, updateRow_apply, one_apply]
  c32 :=
    show (X.updateRow 2 ((1 : Mat) 1)).det = X 0 2 * X 1 0 - X 0 0 * X 1 2 from by
      simp [det_fin_three, updateRow_apply, one_apply]
      ring
  c33 :=
    show (X.updateRow 2 ((1 : Mat) 2)).det = X 0 0 * X 1 1 - X 0 1 * X 1 0 from by
      simp [det_fin_three, updateRow_apply, one_apply]
  det :=
    show X.det = X 0 0 * (X.updateRow 0 ((1 : Mat) 0)).det +
        X 0 1 * (X.updateRow 0 ((1 : Mat) 1)).det +
        X 0 2 * (X.updateRow 0 ((1 : Mat) 2)).det from by
      simp [det_fin_three, updateRow_apply, one_apply]
      ring

theorem volume_eq (π : Split) (X : Mat) :
    volumes π (graph π X) = squares (signed X) :=
  funext fun t => congrArg (fun z : ℝ => z^2) (block_det π X t)

theorem graph_bounds (π : Split) (X : Mat) (h : Within (graph π X)) :
    ∀ t, |signed X t| ≤ 1 :=
  fun t =>
    have h' : (signed X t)^2 ≤ (1 : ℝ)^2 := by
      simpa only [block_det, one_pow] using h (choose π t)
    (sq_le_sq.mp h').trans (abs_one.le)

theorem score_identity (π : Split) (X : Mat) :
    scoreAt (squares (signed X)) 0 = score 1 X :=
  have ht := top_graph π X
  have hb := bottom_graph π X
  have h0 : choose π 0 = π := rfl
  have hc := chosen_complement π (graph π X) 0
  by
    rw [← volume_eq π, score_formula, ← choose_near, ← choose_near]
    simp only [volumes, hc.1, hc.2, score]
    rw [h0, ht, hb]

theorem filter_large {v : Vector20} (hv : ∀ j, v j ≤ 1) (h : Filters v)
    (i : Index) (hi : 9/25 < v i) : scoreAt v i ≤ 0 :=
  have hb : nearSum v (opp i) ≤ 9 :=
    calc
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hv _
      _ = _ := by norm_num
  (score_formula v i).le.trans
    ((h i).resolve_right fun h' => by linarith only [hi, hb, h'.2])

/-- The remaining external statement includes the symmetry reduction.
It concerns exactly the signed coordinates of a bounded 3 by 3 chart.
The relabelling preserves the base and the distance coefficients. -/
def GeometricCover : Prop :=
  ∀ p : Vector20, Coordinates p → (∀ i, |p i| ≤ 1) → Filters (squares p) →
    ∃ (z : Vector20) (r : IVec) (e : Equiv.Perm Index),
      Coordinates z ∧ Model r ∧
      e 0 = 0 ∧ (∀ i j, entry (e i) (e j) = entry i j) ∧
      (∀ i, |z i| = |p (e i)|) ∧
      (∀ i, r i ≠ 0 → 3/5 < |z i|) ∧
      (∀ i, r i = 0 → |z i| ≤ 1/400)

theorem transfer_scores {p z : Vector20} (e : Equiv.Perm Index)
    (hM : ∀ i j, entry (e i) (e j) = entry i j)
    (he : ∀ i, |z i| = |p (e i)|) (i : Index) :
    scoreAt (squares z) i = scoreAt (squares p) (e i) :=
  calc
    _ = ∑ j, (entry (e i) (e j) : ℝ) * squares p (e j) :=
      Finset.sum_congr rfl fun j _ =>
        have hq : squares z j = squares p (e j) :=
          (sq_abs (z j)).symm.trans
            ((congrArg (fun u : ℝ => u^2) (he j)).trans (sq_abs (p (e j))))
        by rw [hM, hq]
    _ = _ := Equiv.sum_comp e (fun j => (entry (e i) j : ℝ) * squares p j)

theorem routed (h : GeometricCover) : Cover :=
  fun π X hw hh =>
    let p := signed X
    have hb := graph_bounds π X hw
    have hs : Filters (squares p) := by
      simpa only [volume_eq] using volume_filters π _ hh
    have hu : ∀ i, squares p i ≤ 1 :=
      fun i => (congrFun (volume_eq π X).symm i).le.trans (hw (choose π i))
    (h p (signed_coordinates X) hb hs).elim fun z h₁ =>
    h₁.elim fun r h₂ => h₂.elim fun e h₃ =>
      have hc := h₃.1
      have hm := h₃.2.1
      have h0 := h₃.2.2.1
      have ha := h₃.2.2.2.1
      have he := h₃.2.2.2.2.1
      have hl := h₃.2.2.2.2.2.1
      have ht := transfer_scores e ha he
      have region : Region r z :=
        ⟨fun i => (he i).le.trans (hb _), hl, h₃.2.2.2.2.2.2,
          fun i hi =>
            have hpi : 3/5 < |p (e i)| := (hl i hi).trans_eq (he i)
            have hq : 9/25 < squares p (e i) := by
              change 9/25 < p (e i) ^ 2
              nlinarith only [hpi, sq_abs (p (e i))]
            (ht i).le.trans (filter_large hu hs _ hq)⟩
      ⟨z, hc, (ht 0).trans
          ((congrArg (scoreAt (squares p)) h0).trans (score_identity π X)),
        r, hm, region⟩

theorem real_six_three_of_geometric_cover (h : GeometricCover)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x) :=
  bound_of_cover (routed h) U hU

end GTZ
