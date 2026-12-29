import MarkedFlipSurface

/-!
Changing the input from W to the polytope Q before stacking.
The new apex violates exactly the row u of Q. The side inequalities
of W are positive combinations of that row and the remaining rows.
The proof checks this new halfspace description in both directions.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {Q : Finset Space} {p : Space} {R : HullRows Q ι} {u : ι}

/-- The apex is beyond the chosen facet and strictly inside all other
supporting halfspaces. The original vertex set is nonempty. -/
structure Stacked (p : Space) (R : HullRows Q ι) (u : ι) : Prop where
  nonempty : Q.Nonempty
  beyond : R.b u < R.h u p
  below : ∀ i, i ≠ u → R.h i p < R.b i

namespace Stacked

abbrev Side (u : ι) := {i : ι // i ≠ u}
abbrev Row (u : ι) := Option (Bool × Side u)

def gap (p : Space) (R : HullRows Q ι) (u : ι) : ℝ := R.h u p - R.b u

def slack (p : Space) (R : HullRows Q ι) {u : ι} (i : Side u) : ℝ :=
  R.b i - R.h i p

def wall (p : Space) (R : HullRows Q ι) {u : ι} (i : Side u) : Space →ₗ[ℝ] ℝ :=
  slack p R i • R.h u + gap p R u • R.h i

def limit (p : Space) (R : HullRows Q ι) {u : ι} (i : Side u) : ℝ :=
  slack p R i * R.b u + gap p R u * R.b i

def normal (p : Space) (R : HullRows Q ι) (u : ι) : Row u → Space →ₗ[ℝ] ℝ
  | none => R.h u
  | some (false,i) => R.h i
  | some (true,i) => wall p R i

def level (p : Space) (R : HullRows Q ι) (u : ι) : Row u → ℝ
  | none => R.h u p
  | some (false,i) => R.b i
  | some (true,i) => limit p R i

theorem gap_pos (s : Stacked p R u) : 0 < gap p R u := sub_pos.mpr s.beyond

theorem slack_pos (s : Stacked p R u) (i : Side u) : 0 < slack p R i :=
  sub_pos.mpr (s.below i i.property)

theorem wall_apply (p : Space) (R : HullRows Q ι) (i : Side u) (x : Space) :
    wall p R i x = slack p R i * R.h u x + gap p R u * R.h i x := rfl

theorem apex_eq (p : Space) (R : HullRows Q ι) (i : Side u) :
    wall p R i p = limit p R i := by
  rw [wall_apply]
  unfold limit gap slack
  ring

theorem on_vertices (s : Stacked p R u) (i : Row u) :
    ∀ x ∈ insert p Q, normal p R u i x ≤ level p R u i := by
  intro x hx
  rcases Finset.mem_insert.mp hx with e | mem
  · subst x
    rcases i with _ | ⟨b,j⟩
    · exact le_rfl
    cases b
    · exact (s.below j j.property).le
    · exact (apex_eq p R j).le
  · have inside := (R.describes x).mp (subset_convexHull ℝ _ mem)
    rcases i with _ | ⟨b,j⟩
    · exact (inside u).trans s.beyond.le
    cases b
    · exact inside j
    · exact add_le_add (mul_le_mul_of_nonneg_left (inside u) (s.slack_pos j).le)
        (mul_le_mul_of_nonneg_left (inside j) s.gap_pos.le)

theorem le_rows (s : Stacked p R u) {x : Space}
    (hx : x ∈ convexHull ℝ (↑(insert p Q : Finset Space) : Set Space)) (i : Row u) :
    normal p R u i x ≤ level p R u i :=
  convexHull_min (show (↑(insert p Q : Finset Space) : Set Space) ⊆
    {z | normal p R u i z ≤ level p R u i} from s.on_vertices i)
    (convex_halfSpace_le (normal p R u i).isLinear _) hx

/-- In the apex plane the side inequalities reduce to a bounded
polytope's recession inequalities. They leave only the apex itself. -/
private theorem top_unique (s : Stacked p R u) {x : Space}
    (hx : ∀ i, normal p R u i x ≤ level p R u i) (top : R.h u x = R.h u p) :
    x = p := by
  obtain ⟨q,hq⟩ := s.nonempty
  by_contra ne
  have notZero : q + (x-p) ≠ q := by simpa [sub_eq_zero] using ne
  obtain ⟨i,rise⟩ := increasing_row R hq notZero
  rw [map_add,map_sub] at rise
  by_cases e : i = u
  · rw [e,top,sub_self,add_zero] at rise
    exact lt_irrefl _ rise
  let j : Side u := ⟨i,e⟩
  have test : wall p R j x ≤ wall p R j p := by
    rw [apex_eq]
    exact hx (some (true,j))
  rw [wall_apply,wall_apply,top] at test
  have le : R.h i x ≤ R.h i p := le_of_mul_le_mul_left (le_of_add_le_add_left test) s.gap_pos
  exact (not_le_of_gt rise) (add_le_of_nonpos_right (sub_nonpos.mpr le))

/-- At finite depth, intersect the ray from p with the old facet plane. -/
private theorem back_to_facet (s : Stacked p R u) {x : Space}
    (hx : ∀ i, normal p R u i x ≤ level p R u i)
    (between : R.b u < R.h u x) (below : R.h u x < R.h u p) :
    ∃ y ∈ convexHull ℝ (Q : Set Space), x ∈ segment ℝ p y := by
  let d := R.h u p - R.h u x
  let g := gap p R u
  have hd : 0 < d := sub_pos.mpr below
  have hg : 0 < g := s.gap_pos
  have small : d ≤ g := sub_le_sub_left between.le _
  let y := p + (g / d) • (x-p)
  have fy (i : ι) : R.h i y = R.h i p + (g / d) * (R.h i x - R.h i p) := by
    simp only [y,map_add,map_smul,map_sub,smul_eq_mul]
  have hface : R.h u y = R.b u := by
    rw [fy,show R.h u x - R.h u p = -d from (neg_sub _ _).symm,mul_neg,
      div_mul_cancel₀ _ hd.ne']
    dsimp only [g,gap]
    ring
  have side (i : Side u) : R.h i y ≤ R.b i := by
    have test : wall p R i x ≤ wall p R i p := by
      rw [apex_eq]
      exact hx (some (true,i))
    rw [wall_apply,wall_apply] at test
    have estimate : g * (R.h i x - R.h i p) ≤ d * (R.b i - R.h i p) := by
      dsimp only [g,d]
      unfold slack at test
      linarith only [test]
    rw [fy,add_comm,← le_sub_iff_add_le,div_mul_eq_mul_div,
      div_le_iff₀ hd,mul_comm (R.b i - R.h i p)]
    exact estimate
  refine ⟨y,(R.describes y).mpr ?_,1 - d/g,d/g,?_,(div_pos hd hg).le,by ring,?_⟩
  · intro i
    by_cases e : i = u
    · subst i; exact hface.le
    · exact side ⟨i,e⟩
  · exact sub_nonneg.mpr ((div_le_one hg).mpr small)
  · have cancel : d/g * (g/d) = 1 := by
      rw [div_mul_div_cancel₀ hg.ne', div_self hd.ne']
    dsimp only [y]
    rw [sub_smul,one_smul,smul_add,smul_smul,cancel,one_smul,← add_assoc,sub_add_cancel]
    exact add_sub_cancel _ _

theorem of_rows (s : Stacked p R u) {x : Space}
    (hx : ∀ i, normal p R u i x ≤ level p R u i) :
    x ∈ convexHull ℝ (↑(insert p Q : Finset Space) : Set Space) := by
  have sub : (Q : Set Space) ⊆ (↑(insert p Q : Finset Space) : Set Space) := Finset.subset_insert _ _
  have hp : p ∈ convexHull ℝ (↑(insert p Q : Finset Space) : Set Space) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  rcases lt_or_ge (R.b u) (R.h u x) with outer | inner
  · have upper : R.h u x ≤ R.h u p := hx none
    rcases eq_or_lt_of_le upper with top | below
    · exact (s.top_unique hx top).symm ▸ hp
    obtain ⟨y,hy,seg⟩ := s.back_to_facet hx outer below
    exact (convex_convexHull ℝ _).segment_subset hp (convexHull_mono sub hy) seg
  · apply convexHull_mono sub
    apply (R.describes x).mpr
    intro i
    by_cases e : i = u
    · subst i; exact inner
    · exact hx (some (false,⟨i,e⟩))

def rows (s : Stacked p R u) : HullRows (insert p Q) (Row u) where
  h := normal p R u
  b := level p R u
  describes := fun _ => ⟨s.le_rows,s.of_rows⟩

/-- Equality in an old supporting row forces the point back into Q. -/
theorem far_mem (s : Stacked p R u) {x : Space}
    (hx : x ∈ convexHull ℝ (↑(insert p Q : Finset Space) : Set Space))
    (i : Side u) (tight : R.h i x = R.b i) :
    x ∈ convexHull ℝ (Q : Set Space) := by
  apply (R.describes x).mpr
  intro j
  by_cases e : j = u
  · subst j
    have test : wall p R i x ≤ limit p R i := s.le_rows hx (some (true,i))
    rw [wall_apply,tight,limit] at test
    exact le_of_mul_le_mul_left (le_of_add_le_add_right test) (s.slack_pos i)
  · exact s.le_rows hx (some (false,⟨j,e⟩))

end Stacked

#print axioms Stacked.rows
#print axioms Stacked.far_mem

end PolytopeGeometry.MarkedFlip
