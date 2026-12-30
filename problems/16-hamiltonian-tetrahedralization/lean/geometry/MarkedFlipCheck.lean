import MarkedFlipProjection
import MarkedFlipAssembly

/-!
Independent imports and exact real-coordinate examples.
The host uses the origin and the three standard basis vectors.
The two choices of d correspond to a true edge and a facet diagonal.
-/

noncomputable section
open Set
namespace PolytopeGeometry.MarkedFlip.Check
open FiveSite

def p : Space := 0
def a : Space := ![1,0,0]
def b : Space := ![0,1,0]
def c : Space := ![0,0,1]
def d : Space := ![1,1,-2]
def e : Space := ![1,1,-1]

theorem spans (z : Space) : affineSpan ℝ ({p,a,b,c,z} : Set Space) = ⊤ := by
  let L := affineSpan ℝ ({p,a,b,c,z} : Set Space)
  have hp : p ∈ L := subset_affineSpan ℝ _ (by simp)
  have ha : a ∈ L := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ L := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ L := subset_affineSpan ℝ _ (by simp)
  apply eq_top_iff.mpr
  intro x _
  have h := L.smul_vsub_vadd_mem (x 0) ha hp (L.smul_vsub_vadd_mem (x 1) hb hp
    (L.smul_vsub_vadd_mem (x 2) hc hp hp))
  have eq : x 0 • (a -ᵥ p) +ᵥ (x 1 • (b -ᵥ p) +ᵥ (x 2 • (c -ᵥ p) +ᵥ p)) = x := by
    funext i
    fin_cases i <;> simp [a,b,c,p,vsub_eq_sub,vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rwa [eq] at h

def roof (k : ℝ) : Space →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + k * x 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

private theorem roof_eval (k x y z : ℝ) : roof k ![x,y,z] = x+y+k*z := rfl

/-- A nonsymmetric lift. The rays hit the plane at scales
1/4, 1/4, 1/3, 1/2. The crossing divides cd in the ratio 1 to 3
in projection and 1 to 2 in space. -/
theorem strict_example : Exchange (points p a b c d) (around (points p a b c d)) := by
  have cross : ProjectedCross p a b c d := by
    refine ⟨1/4,1/4,1/3,1/2,by norm_num,by norm_num,by norm_num,by norm_num,
      ![1/8,1/8,0], ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩,
      3/4,1/4,by norm_num,by norm_num,by norm_num,?_⟩
    all_goals
      funext i
      fin_cases i <;> norm_num [rayPoint, p, a, b, c, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply projected_strict (spans d) cross (roof (3/4)) <;> norm_num [roof_eval,p,a,b,c,d]

/-- A parallelogram in the plane x+y+z=1, with p off that plane. -/
theorem flat_example : Exchange (points p a b c e) (switched (points p a b c e)) := by
  have cross : ProjectedCross p a b c e := by
    refine ⟨1/2,1/2,1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num,
      ![1/4,1/4,0], ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩,
      1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    all_goals
      funext i
      fin_cases i <;> norm_num [rayPoint, p, a, b, c, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply projected_diagonal (spans e) cross (roof 1) <;> norm_num [roof_eval,p,a,b,c,e]

example : HamiltonianMesh {p,a,b,c,d}
    ![{p,a,c,d}, {a,b,c,d}, {p,b,c,d}] := by
  have h := strict_example.new
  rw [vertices, show (Finset.univ : Finset Site) = {0,1,2,3,4} by decide] at h
  simp only [Finset.image_insert, Finset.image_singleton] at h
  exact h

example : HamiltonianMesh {p,a,b,c,e} ![{p,a,c,e}, {p,b,c,e}] := by
  have h := flat_example.new
  rw [vertices, show (Finset.univ : Finset Site) = {0,1,2,3,4} by decide] at h
  simp only [Finset.image_insert, Finset.image_singleton] at h
  exact h

#print axioms FiveSite.Relation.mesh
#print axioms strict_change
#print axioms diagonal_change
#print axioms projected_strict
#print axioms projected_diagonal
#print axioms Exchange.same_region
#print axioms Exchange.open_edge
#print axioms Exchange.external
#print axioms Exchange.simultaneous
#print axioms Piece.Apart.seam
#print axioms count_bound
#print axioms assemble
#print axioms strict_example
#print axioms flat_example

end PolytopeGeometry.MarkedFlip.Check
