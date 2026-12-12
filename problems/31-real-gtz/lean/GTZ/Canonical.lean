import GTZ.Forms
import GTZ.Exact

/-!
A geometric description in graph coordinates. The matrix X can be
permuted, possibly transposed, and signed on its two axes to produce
one of the three arrays in Theorem 1.1. No prescribed ordering or
maximum-volume hypothesis is needed for the converse.
-/
noncomputable section
namespace GTZ
open Matrix

def ChartModel (X : Mat) : Prop :=
  ∃ (s : Axes) (t : Template), Signs (s.motion.act (signed X)) t.values

def Classified (U : Rows) : Prop :=
  ∃ (π : Split) (X A : Mat), U = graph π X * A ∧ A.det ≠ 0 ∧ ChartModel X

theorem chart_iff (X : Mat) : Matches (signed X) ↔ ChartModel X :=
  ⟨fun h => h.elim fun r hr => hr.elim fun e he =>
    (Axes.realize e he.2.1 he.2.2.1).elim fun s hs =>
      (Template.of_model he.1).elim fun t ht =>
        ⟨s,t,(signs_iff (s.motion.valid _ (signed_coordinates X)) t).mpr fun i =>
          calc
            _ = (signed X (s.motion.e i))^2 := by
              rw [← sq_abs, s.motion.magnitude, sq_abs]
            _ = _ := by rw [hs,he.2.2.2,ht]⟩,
   fun h => h.elim fun s hs => hs.elim fun t ht =>
     ⟨t.ref,s.motion.e,t.is_model,s.motion.fix,s.motion.coeff,fun i =>
       (sq_abs _).symm.trans
         ((congrArg (fun y : ℝ => y^2) (s.motion.magnitude (signed X) i).symm).trans
           ((sq_abs _).trans (((signs_iff (s.motion.valid _ (signed_coordinates X)) t).mp ht) i)))⟩⟩

theorem matches_bounded {p : Vector20} (hm : Matches p) (i : Index) : p i^2 ≤ 1 :=
  hm.elim fun r hr => hr.elim fun e he =>
    have eq : p i ^ 2 = (r (e.symm i):ℝ)/576 := by
      simpa only [e.apply_symm_apply] using he.2.2.2 (e.symm i)
    if hz : r (e.symm i) = 0 then by rw [eq,hz]; norm_num
    else
      have h := (support_info he.1).1.2.2.1 _ hz
      have cap : (r (e.symm i):ℝ) ≤ 576 := by exact_mod_cast h.2
      by rw [eq]; linarith only [cap]

theorem matches_within (π : Split) (X : Mat) (hm : Matches (signed X)) :
    Within (graph π X) :=
  fun σ => (label_preserves (graph π X) π σ).elim fun i hi =>
    calc
      _ = (signed X i)^2 := by rw [← block_det π X i, ← sq_abs, ← hi.1, sq_abs]
      _ ≤ _ := matches_bounded hm i

theorem model_iff_classified (U : Rows) : RealizesModel U ↔ Classified U :=
  ⟨fun h => h.elim fun π hp => hp.elim fun X hx => hx.elim fun A ha =>
    ⟨π,X,A,ha.1,fun e => ne_of_gt ha.2.1 (by rw [e]; norm_num),(chart_iff X).mp ha.2.2.2⟩,
   fun h => h.elim fun π hp => hp.elim fun X hx => hx.elim fun A ha =>
    have hm := (chart_iff X).mpr ha.2.2
    ⟨π,X,A,ha.1,sq_pos_of_ne_zero ha.2.1,matches_within π X hm,hm⟩⟩

theorem classified_are_tight (U : Rows) (hU : Uᵀ * U = 1) (h : Classified U)
    (σ : Split) (ha : (topRows U σ).det ≠ 0) : Tight U σ :=
  all_tight U hU ((model_iff_classified U).mpr h) σ ha

end GTZ
