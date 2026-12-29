import MarkedFlipExampleCycle
import MarkedFlipTraversal

/-!
Independent import of the complete triangular example. The construction
starts at five extreme vertices, adds exactly one new extreme vertex,
and uses every vertex of the resulting six-site polytope. All incidence,
support and projection hypotheses here are proved on the stated input.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Triangular
open FiveSite

theorem input_extreme : IsVertexSet (vertices P) := signs.extreme

theorem six : (insert p (vertices P) : Finset Space).card = 6 := by
  rw [Finset.card_insert_of_not_mem stacked.new_apex,vertices,
    Finset.card_image_of_injective _ signs.inj]
  decide

theorem old_count : (data.triangles.erase {a,b,c}).card = 5 := by
  rw [cycle.count,omitted_face,Finset.card_singleton]

theorem marked_facets :
    ContactFacet (insert p (vertices P)) {p,a,c} ∧ ContactFacet (insert p (vertices P)) {p,b,c} :=
  cycle.contacts stacked rank front triangulation incoming outgoing

theorem marked_six_vertex :
    IsVertexSet (insert p (vertices P)) ∧
    ∃ (n : ℕ) (cells : Fin n → Finset Space), HamiltonianMesh (insert p (vertices P)) cells ∧
      (∀ v ∈ insert p (vertices P), ∃ i, v ∈ cells i) ∧ 5 ≤ n ∧ n ≤ 6 ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ cells j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ cells j) := by
  have h := traversal stacked input_extreme front triangulation incidence cycle
    incoming outgoing every_omission
  rw [old_count,omitted_face,Finset.card_singleton] at h
  exact h

#print axioms six
#print axioms old_count
#print axioms marked_facets
#print axioms marked_six_vertex


/- Exact order on the same triangular example. Use finite site labels
for combinatorial equalities. All geometric statements use the injection
into real three-space and the proved cone and exchange theorems. -/

def site : Fin 6 → Space := ![a,c,y,b,x,p]

def originalLabels (i : Fin 5) : Finset (Fin 6) :=
  insert 5 ((label i.succ).image Fin.castSucc)

def newLabels : Fin 6 → Finset (Fin 6) :=
  ![{5,0,1,4}, {5,0,2,4}, {5,0,2,3}, {5,2,3,4}, {2,1,3,4}, {5,1,3,4}]

def old (i : Fin 5) := (originalLabels i).image site
def chain (i : Fin 6) := (newLabels i).image site
def localP := points p y c b x
private def localLabels : Site → Fin 6 := ![5,2,1,3,4]

private theorem site_old : site ∘ Fin.castSucc = P := by
  funext i
  fin_cases i <;> rfl

private theorem site_local : site ∘ localLabels = localP := by
  funext i
  fin_cases i <;> rfl

private theorem all_sites :
    Finset.univ.image site = insert p (vertices P) := by
  have eq : (Finset.univ : Finset (Fin 6)) =
      insert 5 ((Finset.univ : Finset Site).image Fin.castSucc) := by decide
  rw [eq,Finset.image_insert,Finset.image_image,site_old]
  rfl

private theorem site_inj : Function.Injective site := by
  have h : (Finset.univ.image site).card = (Finset.univ : Finset (Fin 6)).card := by
    rw [all_sites,six,Finset.card_univ,Fintype.card_fin]
  exact fun _ _ e => Finset.injOn_of_card_image_eq h (Finset.mem_univ _) (Finset.mem_univ _) e

private theorem old_eq (i : Fin 5) : old i = insert p (data.face i.succ) := by
  rw [old,originalLabels,Finset.image_insert,Finset.image_image,site_old,
    FacetRows.face,labels]
  rfl

private theorem old_sub (i : Fin 5) :
    data.face i.succ ∈ data.triangles.erase {a,b,c} := by
  rw [← face0]
  refine Finset.mem_erase.mpr ⟨fun h => ?_,data.mem_triangles _⟩
  exact Fin.succ_ne_zero i (data.face_injective label_inj h)

private theorem original_cone : ConeMesh p (insert p (vertices P)) (range old) := by
  have cover : range old = (fun X : Finset Space => insert p X) ''
      (↑(data.triangles.erase {a,b,c}) : Set (Finset Space)) := by
    ext X
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_, old_sub i,(old_eq i).symm⟩
    · rintro ⟨Y,hY,rfl⟩
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hY
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
      have j0 : j ≠ 0 := fun h => ne ((congrArg data.face h).trans face0)
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero j0
      exact ⟨i,old_eq i⟩
  rw [cover]
  exact (stacked.far triangulation ⟨_,old_sub 0⟩).cones

private theorem deleted_label (i : Site) :
    cell localP i = ((Finset.univ.erase i).image localLabels).image site := by
  rw [Finset.image_image,site_local,cell]

private theorem old_pair (i : Fin 2) : original localP i =
    old ⟨i.val+3,by omega⟩ := by
  have table : ∀ i : Fin 2, (Finset.univ.erase (oldOrder i)).image localLabels =
      originalLabels ⟨i.val+3,by omega⟩ := by decide
  rw [original_cells,old]
  exact (deleted_label _).trans (congrArg (Finset.image site) (table i))

private theorem kept_cell (i : Fin 3) :
    chain ⟨i.val,by omega⟩ = old ⟨i.val,by omega⟩ := by
  have table : ∀ i : Fin 3, newLabels ⟨i.val,by omega⟩ =
      originalLabels ⟨i.val,by omega⟩ := by decide
  exact congrArg (Finset.image site) (table i)

private theorem new_cell (i : Fin 3) : chain ⟨i.val+3,by omega⟩ = around localP i := by
  have table : ∀ i : Fin 3, newLabels ⟨i.val+3,by omega⟩ =
      (Finset.univ.erase (strictOrder i)).image localLabels := by decide
  rw [around_cells]
  exact (congrArg (Finset.image site) (table i)).trans (deleted_label _).symm

/-- The marked edge cy is a strict move. The spatial relation is
p + 2y + 4c = 3b + 4x. -/
theorem change : Exchange localP (around localP) := by
  apply strict_change
  · have h := (original_cone.tetra _ (Set.mem_range_self (3 : Fin 5))).2.2.1
    have eq : old 3 = {p,y,c,b} := (old_pair 0).symm
    rw [eq] at h
    apply eq_top_iff.mpr
    rw [← h]
    apply affineSpan_mono
    simp [Set.insert_subset_iff]
  · refine ⟨3/7,4/7,1/7,2/7,4/7,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [p,y,c,b,x]

private theorem old_distinct : Function.Injective old := by
  have test : Function.Injective originalLabels := by unfold Function.Injective; decide
  exact fun _ _ h => test (Finset.image_injective site_inj h)

private theorem outside {i : Fin 5} (small : i.val < 3) : Exterior localP (old i) := by
  have mem := Set.mem_range_self (f := old) i
  obtain ⟨four,_,rank',apex⟩ := original_cone.tetra _ mem
  refine ⟨four,rank',apex,?_,?_⟩
  · intro j
    rw [old_pair]
    intro h
    have eq := congrArg Fin.val (old_distinct h)
    simp only at eq
    omega
  · intro j
    rw [old_pair]
    exact original_cone.meets _ mem _ (Set.mem_range_self _)

private theorem classify (i : Fin 6) :
    (∃ k : Fin 5, k.val < 3 ∧ chain i = old k) ∨
    ∃ j, chain i = around localP j := by
  by_cases small : i.val < 3
  · exact Or.inl ⟨⟨i.val,by omega⟩,small,kept_cell ⟨i.val,small⟩⟩
  · let j : Fin 3 := ⟨i.val-3,by omega⟩
    have eq : i = ⟨j.val+3,by omega⟩ := Fin.ext (by simp only [j]; omega)
    exact Or.inr ⟨j,(congrArg chain eq).trans (new_cell j)⟩

/-- The explicit order pacx, paxy, paby, pybx, ycbx, pcbx has six
full-dimensional cells. The last three replace the pair across cy. -/
theorem explicit_mesh : HamiltonianMesh (insert p (vertices P)) chain := by
  have sub (i : Fin 6) : chain i ⊆ insert p (vertices P) := by
    rw [← all_sites]
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem site (Finset.mem_univ _)
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · have test : Function.Injective newLabels := by unfold Function.Injective; decide
    exact fun _ _ h => test (Finset.image_injective site_inj h)
  · intro i
    have sites := sub i
    rcases classify i with ⟨j,_,h⟩ | ⟨j,h⟩ <;> rw [h] at sites ⊢
    · have oldCell := original_cone.tetra _ (Set.mem_range_self j)
      exact ⟨oldCell.1,sites,oldCell.2.2.1⟩
    · exact ⟨(change.new.tetra j).1,sites,(change.new.tetra j).2.2⟩
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
      convexHull_mono (Finset.coe_subset.mpr (sub i))) ?_
    intro z hz
    obtain ⟨W,⟨i,rfl⟩,inside⟩ := original_cone.covers z hz
    apply Set.mem_iUnion.mpr
    by_cases small : i.val < 3
    · refine ⟨⟨i.val,by omega⟩,?_⟩
      rw [kept_cell ⟨i.val,small⟩]
      exact inside
    let j : Fin 2 := ⟨i.val-3,by omega⟩
    have same : original localP j = old i := by
      rw [old_pair]
      exact congrArg old (Fin.ext (by simp only [j]; omega))
    have inPair : z ∈ ⋃ a, convexHull ℝ (around localP a : Set Space) := by
      rw [← change.same_region]
      exact Set.mem_iUnion.mpr ⟨j,by rw [same]; exact inside⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp inPair
    exact ⟨⟨k.val+3,by omega⟩,by rw [new_cell]; exact hk⟩
  · intro i j
    rcases classify i with ⟨u,hu,eu⟩ | ⟨u,eu⟩ <;>
      rcases classify j with ⟨v,hv,ev⟩ | ⟨v,ev⟩ <;> rw [eu,ev]
    · exact original_cone.meets _ (Set.mem_range_self u) _ (Set.mem_range_self v)
    · exact (change.external (outside hu) v).1
    · exact (change.external (outside hv) u).1.symm
    · exact change.new.meets u v
  · intro i j succ
    have test : ∀ i j : Fin 6, i.val + 1 = j.val → (newLabels i ∩ newLabels j).card = 3 :=
      by decide
    rw [Finset.filter_mem_eq_inter,chain,chain,← Finset.image_inter _ _ site_inj,
      Finset.card_image_of_injective _ site_inj]
    exact test i j succ

theorem explicit_marks :
    ({p,a,c} : Finset Space) ⊆ chain 0 ∧ ({p,b,c} : Finset Space) ⊆ chain 5 := by
  have e0 : chain 0 = {p,a,c,x} := by
    change ({5,0,1,4} : Finset (Fin 6)).image site = _
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  have e5 : chain 5 = {p,c,b,x} := by
    change ({5,1,3,4} : Finset (Fin 6)).image site = _
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  rw [e0,e5]
  simp [Finset.insert_subset_iff]

#print axioms explicit_mesh
#print axioms explicit_marks

end PolytopeGeometry.MarkedFlip.Check.Triangular
