import MarkedFlipFacetCycle
import MarkedFlipShape

/-!
A genuine triangular opening. Q has vertices a,b,c (the standard
unit vectors) and two additional vertices x,y. The apex p is zero.
The opening is abc. The six supporting planes are certified against
the signed dependence of the five points.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Triangular
open FiveSite
open Mixed (score score_eval)

def x : Space := ![1,1/4,2]
def y : Space := ![2,2,2]
def P : Points := points a c y b x

def mass : Mass := ![2/33,22/33,9/33,-(13/33),-(20/33)]

private theorem full : affineSpan ℝ ({a,c,y,b,x} : Set Space) = ⊤ := by
  let L := affineSpan ℝ ({a,c,y,b,x} : Set Space)
  have ha : a ∈ L := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ L := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ L := subset_affineSpan ℝ _ (by simp)
  have hy : y ∈ L := subset_affineSpan ℝ _ (by simp)
  have hx : x ∈ L := subset_affineSpan ℝ _ (by simp)
  have hp : p ∈ L := by
    let t : ℝ := 2/5
    have mem := L.smul_vsub_vadd_mem t ha hy
      (L.smul_vsub_vadd_mem t hb hy (L.smul_vsub_vadd_mem t hc hy hy))
    have eq : t • (a -ᵥ y) +ᵥ (t • (b -ᵥ y) +ᵥ (t • (c -ᵥ y) +ᵥ y)) = p := by
      funext i
      fin_cases i <;> norm_num [t,a,b,c,y,p,vsub_eq_sub,vadd_eq_add,Pi.smul_apply,smul_eq_mul]
    rwa [eq] at mem
  apply eq_top_iff.mpr
  rw [← spans x]
  exact affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨ha,
    Set.insert_subset_iff.mpr ⟨hb,Set.insert_subset_iff.mpr ⟨hc,Set.singleton_subset_iff.mpr hx⟩⟩⟩⟩)

theorem signs : Signed P mass := by
  apply signed_of_barycentric full (α := 2/33) (β := 22/33) (γ := 9/33) (μ := 13/33)
    (ν := 20/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro i
  fin_cases i <;> norm_num [a,b,c,x,y]

def f : Fin 6 → Site := ![2,2,1,1,0,0]
def g : Fin 6 → Site := ![4,3,3,4,4,3]

def normal : Fin 6 → Space →ₗ[ℝ] ℝ :=
  ![score (-1) (-1) (-1), score 1 (-8) 1, score 14 (-8) 1,
    score 2 2 (-3),score (-3) 2 2,score (-7) 4 6]

def level : Fin 6 → ℝ := ![-1,1,14,2,2,6]

private theorem sign_by_label (i : Site) :
    (0 < mass i ↔ i.val ≤ 2) ∧ (mass i < 0 ↔ 3 ≤ i.val) := by
  fin_cases i <;> norm_num [mass]

private theorem signs_fg (k : Fin 6) : 0 < mass (f k) ∧ mass (g k) < 0 := by
  rw [(sign_by_label _).1,(sign_by_label _).2]
  exact (show ∀ k, (f k).val ≤ 2 ∧ 3 ≤ (g k).val by decide) k

private theorem all_pairs (i j : Site) (hi : 0 < mass i) (hj : mass j < 0) :
    ∃ k, f k = i ∧ g k = j := by
  have h : ∀ i j : Site, i.val ≤ 2 → 3 ≤ j.val → ∃ k, f k = i ∧ g k = j := by decide
  exact h i j ((sign_by_label i).1.mp hi) ((sign_by_label j).2.mp hj)

/- Only thirty numerical evaluations are needed. Equality holds on
each facet's three vertices and strict inequality at the remaining two. -/
set_option maxHeartbeats 650000 in
private theorem row_tests (k : Fin 6) (i : Site) :
    if i = f k ∨ i = g k then normal k (P i) < level k else normal k (P i) = level k := by
  fin_cases k <;> fin_cases i <;>
    norm_num [P,points,f,g,normal,level,a,b,c,x,y,score_eval] <;> decide

def data : FacetRows P mass (Fin 6) where
  signed := signs
  strict := by change (0 : ℝ) < 2/33; norm_num
  first := f
  second := g
  signs := signs_fg
  pairs := all_pairs
  L := normal
  b := level
  row := by
    intro k
    refine ⟨?_,?_,?_⟩
    · simpa using row_tests k (f k)
    · simpa using row_tests k (g k)
    · intro i hi hj
      simpa [hi,hj] using row_tests k i

theorem stacked : Stacked p data.rows 0 := by
  refine ⟨⟨P 0,Finset.mem_image_of_mem P (Finset.mem_univ _)⟩,?_,?_⟩
  · change (-1 : ℝ) < score (-1) (-1) (-1) p
    norm_num [p]
  · intro i ne
    change normal i p < level i
    fin_cases i <;> norm_num [level,p] at ne ⊢

def label : Fin 6 → Finset Site :=
  ![{0,1,3},{0,1,4},{0,2,4},{0,2,3},{1,2,3},{1,2,4}]

theorem labels (i : Fin 6) : data.labels i = label i := by
  change Finset.univ.erase (f i) ∩ Finset.univ.erase (g i) = label i
  exact (show ∀ i, Finset.univ.erase (f i) ∩ Finset.univ.erase (g i) = label i by decide) i

theorem label_inj : Function.Injective data.labels := by
  have inj : Function.Injective label := by unfold Function.Injective; decide
  rw [show data.labels = label from funext labels]
  exact inj

theorem face0 : data.face 0 = {a,b,c} := by
  rw [FacetRows.face,labels]
  change ({0,1,3} : Finset Site).image P = _
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,Finset.pair_comm b c]
  rfl

theorem front : Opening data.rows 0 {a,b,c} := by
  rw [← face0]
  exact data.opening 0

theorem triangulation : SurfaceAway data.rows 0
    (↑(data.triangles.erase {a,b,c}) : Set (Finset Space)) := by
  rw [← face0]
  exact data.off_opening label_inj 0

theorem rank : affineSpan ℝ (vertices P : Set Space) = ⊤ := by
  rw [coe_vertices]
  exact signs.full

#print axioms data
#print axioms stacked
#print axioms front
#print axioms triangulation

end PolytopeGeometry.MarkedFlip.Check.Triangular
