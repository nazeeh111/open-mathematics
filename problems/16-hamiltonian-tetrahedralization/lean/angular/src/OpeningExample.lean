import OpeningSpokes
import MarkedFlipTriangularAssembly

/-!
# A nonvacuous spatial test on the existing five-vertex input

The apex is the origin. At the vertex y of the original bipyramid there
are four neighboring sites. Recover the two owners of every incident
edge from the triangulation. Using exact coordinates, rule out every
projected alignment at y, then invoke the general free-spoke theorem.
-/

noncomputable section
open Set
open scoped Classical
open PolytopeGeometry PolytopeGeometry.FiveSite PolytopeGeometry.MarkedFlip
open PolytopeGeometry.MarkedFlip.Check PolytopeGeometry.MarkedFlip.Check.Triangular
open PlaneCharge.Spatial
namespace PlaneCharge.Example

def far : Set (Finset Space) := ↑(data.triangles.erase {a,b,c})
def aroundY := nearby (vertices P) far y

theorem other (i : Fin 6) (hi : i ≠ 0) :
    (label i).image P ∈ far := by
  have eq : data.face i = (label i).image P := by rw [FacetRows.face,labels]
  rw [← eq,far,← face0]
  exact Finset.mem_erase.mpr ⟨fun h => hi (data.face_injective label_inj h),data.mem_triangles _⟩

private theorem ids (j : Site) (ne : j ≠ 2) :
    ∃ u v : Site, u ≠ v ∧
      (∃ i : Fin 6, i ≠ 0 ∧ label i = {2,j,u}) ∧
      (∃ k : Fin 6, k ≠ 0 ∧ label k = {2,j,v}) := by
  have table : ∀ j : Site, j ≠ 2 →
      ∃ u v : Site, u ≠ v ∧
        (∃ i : Fin 6, i ≠ 0 ∧ label i = {2,j,u}) ∧
        (∃ k : Fin 6, k ≠ 0 ∧ label k = {2,j,v}) := by decide
  exact table j ne

private theorem present (j : Site) (ne : j ≠ 2) : ∃ u v, PairAt far y (P j) u v := by
  obtain ⟨u,v,diff,⟨i,ni,e⟩,⟨k,nk,f⟩⟩ := ids j ne
  have one := other i ni
  have two := other k nk
  rw [e,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at one
  rw [f,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at two
  exact ⟨P u,P v,one,two,fun same => diff (signs.inj same)⟩

theorem fan : TwoFaces (vertices P) far y := by
  intro t ht
  obtain ⟨mem,ne,_⟩ := Finset.mem_filter.mp ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  exact present j (fun eq => ne (eq ▸ rfl))

theorem degree : 4 ≤ aroundY.card := by
  let S := Finset.univ.erase (2 : Site)
  have inside : S.image P ⊆ aroundY := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u,v,face,_⟩ := present j (Finset.mem_erase.mp hj).1
    exact (neighbors triangulation face).1
  have le := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ signs.inj,show S.card = 4 by decide] at le
  exact le

def screen : Space →ₗ[ℝ] Point := axes 0 1

def planar : Site → Point := ![(1,0),(0,0),(1/3,1/3),(0,1),(4/13,1/13)]

private theorem projected (v : Space) :
    Stacked.project p data.rows 0 v = (1/(v 0+v 1+v 2)) • v := by
  change 0 + ((Mixed.score (-1) (-1) (-1) 0 - (-1)) /
    (Mixed.score (-1) (-1) (-1) 0 - Mixed.score (-1) (-1) (-1) v)) • (v-0) = _
  have neg : Mixed.score (-1) (-1) (-1) v = -(v 0 + v 1 + v 2) := by
    change (-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (-1:ℝ)*v 2 = _
    ring
  rw [map_zero,neg,zero_add,sub_zero,zero_sub,zero_sub,neg_neg,neg_neg]

theorem picture (i : Site) :
    screen (Stacked.project p data.rows 0 (P i)) = planar i := by
  rw [projected]
  change ((1 / (P i 0 + P i 1 + P i 2) * P i 0),(1 / (P i 0 + P i 1 + P i 2) * P i 1)) =
    planar i
  rw [show (2 : Fin 3) = ⟨2,by decide⟩ from rfl]
  fin_cases i <;> norm_num [P,points,a,b,c,x,y,planar]

set_option maxHeartbeats 600000 in
theorem unaligned : ¬ Alignment (Stacked.project p data.rows 0) far y := by
  rintro ⟨z,u,v,⟨t,t',ne⟩,r,s,_,_,one,eq⟩
  obtain ⟨_,_,hu,_,yu,_⟩ := triple_sites triangulation t
  obtain ⟨_,_,hv,_,yv,_⟩ := triple_sites triangulation t'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have i2 : i ≠ 2 := fun e => yu (show P 2 = P i from congrArg P e.symm)
  have j2 : j ≠ 2 := fun e => yv (show P 2 = P j from congrArg P e.symm)
  have ij : i ≠ j := fun e => ne (congrArg P e)
  have projectedEq := congrArg screen eq
  rw [map_add,map_smul,map_smul,picture i,picture j,show y = P 2 from rfl,picture 2] at projectedEq
  have flat : area (planar i) (planar j) (planar 2) = 0 := by
    rw [← projectedEq,area_affine _ _ _ _ _ _ one,area_end,area_self,mul_zero,mul_zero,add_zero]
  rw [show planar 2 = ((1:ℝ)/3,(1:ℝ)/3) by rfl] at flat
  have ne2 : i.val ≠ 2 := fun h => i2 (Fin.ext h)
  have ne2' : j.val ≠ 2 := fun h => j2 (Fin.ext h)
  have diff : i.val ≠ j.val := fun h => ij (Fin.ext h)
  fin_cases i <;> fin_cases j <;> norm_num [planar,area] at ne2 ne2' diff flat

/-- The geometric conclusion, now with no strip, fan, crossing,
orientation, charge or order assumptions. -/
theorem actual_change : SpokeChange (Stacked.project p data.rows 0) p far y := by
  rcases free_or_aligned stacked triangulation front input_extreme fan degree with yes|h
  · exact yes
  exact (unaligned h.2).elim

#print axioms fan
#print axioms degree
#print axioms unaligned
#print axioms actual_change

end PlaneCharge.Example
