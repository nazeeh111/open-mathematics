import MarkedFlipCheck
import PolytopeBipyramid
import MeshInsertion

/-!
One strict flip and one diagonal switch on adjacent pairs in a real
seven-vertex example. All four pre-existing cells are checked against
the original solid and supports. No assembly premise is postulated.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed
open FiveSite

def r : Space := ![1,1,-(3/2)]
def s : Space := ![-1,1/8,7/4]
def t : Space := ![-1,1/4,13/8]

def right := points p a b c r
def left := points p b s c t
def region : Finset Space := {a,r,s,t,p,b,c}

/-- The two original hosts meet along pbc. The fourth point on the
right makes a strict crossing, while b,s,c,t form a quadrilateral. -/
theorem changeR : Exchange right (around right) := by
  apply strict_change (spans r)
  refine ⟨3/5,2/5,1/5,2/5,2/5,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,?_⟩
  intro i
  fin_cases i <;> norm_num [p,a,b,c,r]

theorem changeL : Exchange left (switched left) := by
  apply diagonal_change
  · let L := affineSpan ℝ ({p,b,s,c,t} : Set Space)
    have hp : p ∈ L := subset_affineSpan ℝ _ (by simp)
    have hb : b ∈ L := subset_affineSpan ℝ _ (by simp)
    have hc : c ∈ L := subset_affineSpan ℝ _ (by simp)
    have hs : s ∈ L := subset_affineSpan ℝ _ (by simp)
    have ha : a ∈ L := by
      have h := L.smul_vsub_vadd_mem (1/8) hb hp
        (L.smul_vsub_vadd_mem (7/4) hc hp (L.smul_vsub_vadd_mem (-1) hs hp hp))
      have eq : (1/8 : ℝ) • (b -ᵥ p) +ᵥ ((7/4 : ℝ) • (c -ᵥ p) +ᵥ
          ((-1 : ℝ) • (s -ᵥ p) +ᵥ p)) = a := by
        funext i
        fin_cases i <;> norm_num [p,a,b,c,s,vsub_eq_sub,vadd_eq_add,Pi.smul_apply,smul_eq_mul]
      rwa [eq] at h
    have ht : t ∈ L := subset_affineSpan ℝ _ (by simp)
    apply eq_top_iff.mpr
    rw [← spans t]
    apply affineSpan_le.mpr
    exact Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨ha,
      Set.insert_subset_iff.mpr ⟨hb,Set.insert_subset_iff.mpr ⟨hc,Set.singleton_subset_iff.mpr ht⟩⟩⟩⟩
  · refine ⟨![-8/9,2/9,14/9],⟨1/9,8/9,by norm_num,by norm_num,by norm_num,?_⟩,
      1/9,8/9,by norm_num,by norm_num,by norm_num,?_⟩
    all_goals
      funext i
      fin_cases i <;> norm_num [b,s,c,t,Pi.smul_apply,smul_eq_mul]

private def axis : Space →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A one-sided version of the existing exposed-face restriction.
It suffices that the smaller trace on the plane is shared. -/
private theorem plane_fit {X Y : Finset Space} (L : Space →ₗ[ℝ] ℝ)
    (below : ∀ x ∈ X, L x ≤ 0) (above : ∀ y ∈ Y, 0 ≤ L y)
    (trace : ∀ x ∈ X, L x = 0 → x ∈ Y) : Fits X Y := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have le : L x ≤ 0 := convexHull_min (show (X : Set Space) ⊆ {z | L z ≤ 0} from below)
    (convex_halfSpace_le L.isLinear 0) hx
  have ge : 0 ≤ L x := convexHull_min (show (Y : Set Space) ⊆ {z | 0 ≤ L z} from above)
    (convex_halfSpace_ge L.isLinear 0) hy
  let F := {z | L z = 0}
  have plane : x ∈ convexHull ℝ F := subset_convexHull ℝ F (le_antisymm le ge)
  have cut := exposed_restrict L 0 (fun _ h => h)
    (fun y h hn => lt_of_le_of_ne (below y h) hn) hx plane
  refine convexHull_mono ?_ cut
  exact fun z hz => ⟨hz.1,trace z hz.1 hz.2⟩

theorem original_fit (i j : Fin 2) :
    Fits (original right i) (original left j) ∧ original right i ≠ original left j := by
  have rightCells : original right = ![{p,a,b,c},{p,a,b,r}] := rfl
  have leftCells : original left = ![{p,b,s,c},{p,b,s,t}] := rfl
  have pos : ∀ x ∈ original right i, 0 ≤ axis x := by
    fin_cases i <;> norm_num [rightCells,axis,a,b,p,c,r]
  have neg : ∀ y ∈ original left j, axis y ≤ 0 := by
    fin_cases j <;> norm_num [leftCells,axis,p,b,c,s,t]
  have sharedR (y : Space) (hy : y ∈ ({p,b} : Finset Space)) : y ∈ original right i := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact old_apex right i
    · have eq : y = b := Finset.mem_singleton.mp hy
      subst y
      fin_cases i <;> simp [rightCells]
  constructor
  · fin_cases j
    · apply plane_fit (-axis) _ _
      · fin_cases i <;> norm_num [axis,rightCells,leftCells,p,b,c,s,t,a,r]
      · intro x h
        exact neg_nonpos.mpr (pos x h)
      · intro y h
        exact neg_nonneg.mpr (neg y h)
    · apply Fits.symm
      apply plane_fit axis neg pos
      intro x hx hz
      apply sharedR
      simp [leftCells] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [p,b,c,s,t,axis] at hz ⊢
  · intro eq
    have ha : a ∈ original left j := by
      rw [← eq]
      fin_cases i <;> simp [rightCells]
    have bad := neg a ha
    norm_num [axis,a] at bad

private def mid (u v : Space) := (1/2 : ℝ) • u + (1/2 : ℝ) • v

private theorem center (u v : Space) : mid u v ∈ segment ℝ u v :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

private theorem span_pair (F : Set Space) (hF : F.Nonempty) (u v w z : Space)
    (uw : mid u w ∈ convexHull ℝ F) (uz : mid u z ∈ convexHull ℝ F)
    (vw : mid v w ∈ convexHull ℝ F) (vz : mid v z ∈ convexHull ℝ F) :
    convexHull ℝ (insert u (insert v (insert w (insert z F)))) ⊆
      convexHull ℝ (insert u (insert v F)) ∪ convexHull ℝ (insert w (insert z F)) := by
  have sub : convexHull ℝ (insert v (insert z F)) ⊆
      convexHull ℝ (insert u (insert v F)) ∪ convexHull ℝ (insert w (insert z F)) := by
    rw [hull_split_at_base hF vz (center v z)]
    exact Set.union_subset ((convexHull_mono (Set.subset_insert _ _)).trans Set.subset_union_left)
      ((convexHull_mono (Set.subset_insert _ _)).trans Set.subset_union_right)
  have outer : mid u w ∈ convexHull ℝ (insert v (insert z F)) :=
    convexHull_mono ((Set.subset_insert z F).trans (Set.subset_insert v _)) uw
  rw [Set.insert_comm v w, hull_split_at_base (Set.insert_nonempty _ _) outer (center u w)]
  apply Set.union_subset
  · have inner := convexHull_mono (Set.subset_insert v F) uz
    rw [Set.insert_comm v z, hull_split_at_base (Set.insert_nonempty _ _) inner (center u z),
      Set.insert_comm z v]
    exact Set.union_subset Set.subset_union_left sub
  · have inner := convexHull_mono (Set.subset_insert z F) vw
    rw [Set.insert_comm w v, hull_split_at_base (Set.insert_nonempty _ _) inner (center v w)]
    exact Set.union_subset sub Set.subset_union_right

private theorem in_face {x : Space} (zero : x 0 = 0) (pos : 0 ≤ x 1) (pos' : 0 ≤ x 2)
    (sum : x 1 + x 2 ≤ 1) : x ∈ convexHull ℝ ({p,b,c} : Set Space) := by
  apply mem_convexHull_of_exists_fintype ![1 - (x 1 + x 2), x 1, x 2] ![p,b,c]
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr sum
    · exact pos
    · exact pos'
  · simp [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp [Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul,p,b,c,zero]

private theorem at_two (u v w : ℝ) : (![u,v,w] : Space) 2 = w := rfl

theorem two_hulls : convexHull ℝ (region : Set Space) ⊆
    convexHull ℝ (vertices right : Set Space) ∪ convexHull ℝ (vertices left : Set Space) := by
  have eqR : (vertices right : Set Space) = ({a,r,p,b,c} : Set Space) := by
    rw [coe_vertices,right,points_range]
    rw [Set.insert_comm p a, Set.pair_comm c r, Set.insert_comm b r, Set.insert_comm p r]
  have eqL : (vertices left : Set Space) = ({s,t,p,b,c} : Set Space) := by
    rw [coe_vertices,left,points_range]
    rw [Set.insert_comm b s, Set.insert_comm p s, Set.pair_comm c t, Set.insert_comm b t,
      Set.insert_comm p t]
  rw [eqR,eqL]
  simp only [region,Finset.coe_insert,Finset.coe_singleton]
  apply span_pair _ (Set.insert_nonempty p {b,c}) a r s t
  all_goals
    apply in_face <;> norm_num [mid,a,r,s,t,at_two,Pi.smul_apply,smul_eq_mul]

def pairR : Piece p := .pair right rfl 3 (around right) changeR
def pairL : Piece p := .pair left rfl 2 (switched left) changeL
def row : Fin 2 → Piece p := ![pairR,pairL]

theorem sides : pairR.Apart pairL := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact original_fit i j

#print axioms changeR
#print axioms changeL
#print axioms two_hulls
#print axioms sides

end PolytopeGeometry.MarkedFlip.Check.Mixed
