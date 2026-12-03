import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

noncomputable section
open Set
open scoped BigOperators

namespace PolytopeGeometry

abbrev Space := Fin 3 → ℝ

/-- A finite set consisting of all the vertices of a full-dimensional polytope.
Each listed point is indispensable for its convex hull. -/
def IsVertexSet (A : Finset Space) : Prop :=
  affineSpan ℝ (A : Set Space) = ⊤ ∧
    ∀ v ∈ A, v ∉ convexHull ℝ ((A : Set Space) \ {v})

/-- Tetrahedra listed in traversal order. Intersection equality enforces
face-to-face contact, including empty intersections and lower-dimensional faces. -/
structure HamiltonianMesh (A : Finset Space) {n : ℕ} (t : Fin n → Finset Space) : Prop where
  nonempty : 0 < n
  distinct : Function.Injective t
  tetra : ∀ i, (t i).card = 4 ∧ t i ⊆ A ∧ affineSpan ℝ (t i : Set Space) = ⊤
  covers : (⋃ i, convexHull ℝ (t i : Set Space)) = convexHull ℝ (A : Set Space)
  meets : ∀ i j, convexHull ℝ (t i : Set Space) ∩ convexHull ℝ (t j : Set Space) =
      convexHull ℝ ((t i : Set Space) ∩ (t j : Set Space))
  follows : ∀ i j, i.val + 1 = j.val → ((t i).filter (· ∈ t j)).card = 3

/-- The exact unrestricted research question, recorded as a proposition. -/
def UniversalExistence : Prop := ∀ A : Finset Space, IsVertexSet A →
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh A t

/-- Coverage forces every original extreme vertex to occur in at least one
tetrahedron, even though covers is stated as equality of solid regions. -/
theorem vertices_used {A : Finset Space} {n : ℕ} {t : Fin n → Finset Space}
    (hA : IsVertexSet A) (mesh : HamiltonianMesh A t) {v : Space} (hv : v ∈ A) :
    ∃ i, v ∈ t i := by
  have h : v ∈ ⋃ i, convexHull ℝ (t i : Set Space) := by
    rw [mesh.covers]
    exact subset_convexHull ℝ _ hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  by_contra miss
  apply hA.2 v hv
  apply convexHull_mono _ hi
  intro y hy
  refine ⟨(mesh.tetra i).2.1 hy, ?_⟩
  intro eq
  exact miss ⟨i, (Set.mem_singleton_iff.mp eq) ▸ hy⟩

theorem tetrahedral_input (A : Finset Space) (full : affineSpan ℝ (A : Set Space) = ⊤)
    (four : A.card = 4) : HamiltonianMesh A (fun _ : Fin 1 => A) := by
  classical
  constructor
  · decide
  · intro i j _; exact Subsingleton.elim i j
  · exact fun _ => ⟨four, Finset.Subset.refl _, full⟩
  · ext z
    exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec,
           fun h => Set.mem_iUnion.mpr ⟨0, h⟩⟩
  · intro i j; simp
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- Barycentric coordinates of the four vertices of a nondegenerate sector.
The poles have indices 0 and 1, the two rim vertices indices 2 and 3. -/
def corner (i j : Fin 4) : ℝ := if i = j then 1 else 0

/-- The fiber calculation for a private sector. The supporting planes of its
two outer triangles give nonnegative pole coordinates on the convex body.
The closed transverse wedge gives the other two inequalities. -/
theorem sector_cut (P : Set (Fin 4 → ℝ)) (conv : Convex ℝ P)
    (vertices : range corner ⊆ P)
    (normalized : ∀ x ∈ P, ∑ i, x i = 1)
    (supports : ∀ x ∈ P, 0 ≤ x 0 ∧ 0 ≤ x 1) :
    P ∩ {x | 0 ≤ x 2 ∧ 0 ≤ x 3} = convexHull ℝ (range corner) := by
  have basis : convexHull ℝ (range corner) = stdSimplex ℝ (Fin 4) :=
    convexHull_basis_eq_stdSimplex (Fin 4)
  apply Subset.antisymm
  · rintro x ⟨hx, h2, h3⟩
    rw [basis]
    refine ⟨?_, normalized x hx⟩
    intro i
    fin_cases i
    · exact (supports x hx).1
    · exact (supports x hx).2
    · exact h2
    · exact h3
  · intro x hx
    have hp := convexHull_min vertices conv hx
    have hs := basis ▸ hx
    exact ⟨hp, hs.1 2, hs.1 3⟩

/-- A bounding ray of a sector exposes exactly the triangle with the
other rim coordinate omitted. This statement uses all real points of P. -/
theorem ray_cut (P : Set (Fin 4 → ℝ)) (conv : Convex ℝ P)
    (vertices : range corner ⊆ P) (normalized : ∀ x ∈ P, ∑ i, x i = 1)
    (supports : ∀ x ∈ P, 0 ≤ x 0 ∧ 0 ≤ x 1) :
    P ∩ {x | x 2 = 0 ∧ 0 ≤ x 3} =
      convexHull ℝ (corner '' {i : Fin 4 | i ≠ 2}) := by
  classical
  let face := corner '' {i : Fin 4 | i ≠ 2}
  apply Subset.antisymm
  · rintro x ⟨hp, hz, hpos⟩
    have hs := (sector_cut P conv vertices normalized supports).le
      (show x ∈ P ∩ {x | 0 ≤ x 2 ∧ 0 ≤ x 3} from ⟨hp, hz.ge, hpos⟩)
    rw [show convexHull ℝ (range corner) = stdSimplex ℝ (Fin 4) from
          convexHull_basis_eq_stdSimplex (Fin 4)] at hs
    let t := (Finset.univ : Finset (Fin 4)).erase 2
    have weight : ∑ i ∈ t, x i = 1 := by
      have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 4))) x (Finset.mem_univ 2)
      simpa only [hz, add_zero, hs.2] using h
    have belong : ∀ i ∈ t, corner i ∈ convexHull ℝ face := by
      intro i hi
      exact subset_convexHull ℝ face ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩
    have h := (convex_convexHull ℝ face).sum_mem (fun i (_ : i ∈ t) => hs.1 i) weight belong
    have eq : ∑ i ∈ t, x i • corner i = x := by
      funext j
      by_cases hj : j = 2
      · subst j; simp [t, corner, Finset.sum_apply, Pi.smul_apply, hz]
      · simp [t, corner, Finset.sum_apply, Pi.smul_apply, hj]
    rwa [eq] at h
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨vertices ⟨i,rfl⟩, by simp [corner, Set.mem_setOf_eq.mp hi],
        by simp [corner]; split <;> norm_num⟩
    · apply conv.inter
      intro u hu v hv a b ha hb _
      exact ⟨by change a * u 2 + b * v 2 = 0; rw [hu.1, hv.1]; ring,
        by change 0 ≤ a * u 3 + b * v 3; exact add_nonneg (mul_nonneg ha hu.2) (mul_nonneg hb hv.2)⟩

#print axioms vertices_used
#print axioms tetrahedral_input
#print axioms sector_cut
#print axioms ray_cut
end PolytopeGeometry
