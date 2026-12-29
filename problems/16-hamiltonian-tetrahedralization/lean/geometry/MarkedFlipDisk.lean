import MarkedFlipRows

/-!
A second route to the mixed example, starting on the two-dimensional
far surface. The three supporting planes contain the triangles abc,
abr and the quadrilateral bcst, respectively. Use bs as its diagonal.
-/

set_option Elab.async false
noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Mixed

def visitedBases : Fin 2 → Finset Space := ![{a,b,c},{b,s,c}]
def omittedBases : Fin 2 → Finset Space := ![{a,b,r},{b,s,t}]
def disk := oldCells visitedBases omittedBases

private theorem disk_cases {X : Finset Space} : X ∈ disk ↔
    X = {a,b,c} ∨ X = {a,b,r} ∨ X = {b,s,c} ∨ X = {b,s,t} := by
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · fin_cases i
      · exact .inl rfl
      · exact .inr (.inr (.inl rfl))
    · fin_cases i
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .inl ⟨0,rfl⟩
    · exact .inr ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inr ⟨1,rfl⟩

private theorem subset_region {X : Finset Space} (hx : X ∈ disk) : X ⊆ region := by
  rcases disk_cases.mp hx with rfl | rfl | rfl | rfl <;>
    simp [region,Finset.insert_subset_iff]

private theorem size_of_scores {u v w : Space}
    (uv : score 1 2 3 u ≠ score 1 2 3 v)
    (uw : score 1 2 3 u ≠ score 1 2 3 w)
    (vw : score 1 2 3 v ≠ score 1 2 3 w) : ({u,v,w} : Finset Space).card = 3 := by
  have h1 : u ≠ v := fun e => uv (congrArg _ e)
  have h2 : u ≠ w := fun e => uw (congrArg _ e)
  have h3 : v ≠ w := fun e => vw (congrArg _ e)
  simp [h1,h2,h3]

private theorem disk_size {X : Finset Space} (hx : X ∈ disk) : X.card = 3 := by
  rcases disk_cases.mp hx with rfl | rfl | rfl | rfl <;>
    apply size_of_scores <;> norm_num [a,b,c,r,s,t,score_eval]

private theorem tri_span {u v w x : Space} {α β γ : ℝ} (one : α + β + γ = 1)
    (eq : α • u + β • v + γ • w = x) :
    x ∈ affineSpan ℝ (↑({u,v,w} : Finset Space) : Set Space) := by
  let P : Fin 3 → Space := ![u,v,w]
  let z : Fin 3 → ℝ := ![α,β,γ]
  have sub : range P ⊆ (↑({u,v,w} : Finset Space) : Set Space) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [P]
  have total : ∑ i, z i = 1 := by simpa [z,Fin.sum_univ_succ,add_assoc] using one
  apply affineSpan_mono ℝ sub
  apply (mem_affineSpan_iff_eq_affineCombination ℝ Space).mpr
  refine ⟨Finset.univ,z,total,?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total]
  simpa [P,z,Fin.sum_univ_succ,add_assoc] using eq.symm

private theorem tri_mem {u v w x : Space} {α β γ : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (one : α+β+γ = 1)
    (eq : α • u + β • v + γ • w = x) :
    x ∈ convexHull ℝ (↑({u,v,w} : Finset Space) : Set Space) := by
  apply mem_convexHull_of_exists_fintype ![α,β,γ] ![u,v,w]
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · simpa [Fin.sum_univ_succ,add_assoc] using one
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_succ,add_assoc] using eq

private theorem support {X : Finset Space} (hx : X ∈ disk) :
    ∃ i, rows.h i p < rows.b i ∧ (∀ x ∈ X, rows.h i x = rows.b i) ∧
      {x | rows.h i x = rows.b i} ⊆ (affineSpan ℝ (X : Set Space) : Set Space) := by
  rcases disk_cases.mp hx with rfl | rfl | rfl | rfl
  · refine ⟨0,?_,?_,?_⟩
    · change score 1 1 1 p < 1
      simp [p]
    · change ∀ x ∈ ({a,b,c} : Finset Space), score 1 1 1 x = 1
      norm_num [a,b,c,score_eval]
    · intro x h
      change score 1 1 1 x = 1 at h
      rw [score_apply] at h
      exact tri_span (by linarith only [h]) (abc_coordinates x)
  · refine ⟨1,?_,?_,?_⟩
    · change score 1 1 (2/3) p < 1
      simp [p]
    · change ∀ x ∈ ({a,b,r} : Finset Space), score 1 1 (2/3) x = 1
      norm_num [a,b,r,score_eval]
    · intro x h
      change score 1 1 (2/3) x = 1 at h
      rw [score_apply] at h
      exact tri_span (by linarith only [h]) (abr_coordinates x)
  · refine ⟨2,?_,?_,?_⟩
    · change score (7/8) 1 1 p < 1
      simp [p]
    · change ∀ x ∈ ({b,s,c} : Finset Space), score (7/8) 1 1 x = 1
      norm_num [b,s,c,score_eval]
    · intro x h
      change score (7/8) 1 1 x = 1 at h
      rw [score_apply] at h
      exact tri_span (by linarith only [h]) (bsc_coordinates x)
  · refine ⟨2,?_,?_,?_⟩
    · change score (7/8) 1 1 p < 1
      simp [p]
    · change ∀ x ∈ ({b,s,t} : Finset Space), score (7/8) 1 1 x = 1
      norm_num [b,s,t,score_eval]
    · intro x h
      change score (7/8) 1 1 x = 1 at h
      rw [score_apply] at h
      exact tri_span (by linarith only [h]) (bst_coordinates x)

private theorem active (i : Fin 9) (h : rows.h i p < rows.b i) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have pos : 0 < level i := by change 0 < rows.b i; simpa [p] using h
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  all_goals exact ((lt_irrefl (0 : ℝ)) pos).elim

private theorem cover (i : Fin 9) (off : rows.h i p < rows.b i)
    (x : Space) (hx : x ∈ convexHull ℝ (region : Set Space)) (eq : rows.h i x = rows.b i) :
    ∃ X ∈ disk, x ∈ convexHull ℝ (X : Set Space) := by
  have h := bounds ((rows.describes x).mp hx)
  rcases active i off with rfl | rfl | rfl
  · change score 1 1 1 x = 1 at eq
    rw [score_apply] at eq
    exact ⟨{a,b,c},disk_cases.mpr (.inl rfl),
      tri_mem (by linarith only [eq,h.bcst]) h.acp (by linarith only [eq,h.abr])
        (by linarith only [eq]) (abc_coordinates x)⟩
  · change score 1 1 (2/3) x = 1 at eq
    rw [score_apply] at eq
    exact ⟨{a,b,r},disk_cases.mpr (.inr (.inl rfl)),
      tri_mem h.bpr h.apr (by linarith only [eq,h.abc]) (by linarith only [eq])
        (abr_coordinates x)⟩
  · change score (7/8) 1 1 x = 1 at eq
    rw [score_apply] at eq
    rcases le_total 0 (7/4 * x 0 + x 2) with hz | hz
    · exact ⟨{b,s,c},disk_cases.mpr (.inr (.inr (.inl rfl))),
        tri_mem h.cps (by linarith only [eq,h.abc]) hz (by linarith only [eq])
          (bsc_coordinates x)⟩
    · exact ⟨{b,s,t},disk_cases.mpr (.inr (.inr (.inr rfl))),
        tri_mem h.pst h.bpt (by linarith only [hz]) (by linarith only [eq])
          (bst_coordinates x)⟩

private theorem facet_fit {X Y : Finset Space} (L : Space →ₗ[ℝ] ℝ)
    (tight : ∀ x ∈ X, L x = 1) (strict : ∀ y ∈ region, y ∈ X ∨ L y < 1)
    (sub : Y ⊆ region) : Fits X Y := by
  apply Fits.symm
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hy,hx⟩
  exact exposed_restrict L 1 tight (fun y h hn => (strict y (sub h)).resolve_left hn) hy hx

private theorem same_facet : Fits {b,s,t} {b,s,c} := by
  let L := score 7 0 4
  have low : ∀ x ∈ ({b,s,t} : Finset Space), L x ≤ 0 := by
    norm_num [L,b,s,t,score_eval]
  have high : ∀ x ∈ ({b,s,c} : Finset Space), 0 ≤ L x := by
    norm_num [L,b,s,c,score_eval]
  have shared : ∀ x ∈ ({b,s,t} : Finset Space), L x = 0 → x ∈ ({b,s,c} : Finset Space) := by
    norm_num [L,b,s,t,c,score_eval]
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have le : L x ≤ 0 := convexHull_min
    (show (↑({b,s,t} : Finset Space) : Set Space) ⊆ {z | L z ≤ 0} from low)
    (convex_halfSpace_le L.isLinear 0) hx
  have ge : 0 ≤ L x := convexHull_min
    (show (↑({b,s,c} : Finset Space) : Set Space) ⊆ {z | 0 ≤ L z} from high)
    (convex_halfSpace_ge L.isLinear 0) hy
  have plane : x ∈ convexHull ℝ {z | L z = 0} :=
    subset_convexHull ℝ _ (le_antisymm le ge)
  have cut := exposed_restrict L 0 (fun _ h => h) (fun z hz hn => lt_of_le_of_ne (low z hz) hn)
    hx plane
  refine convexHull_mono ?_ cut
  exact fun z hz => ⟨hz.1,shared z hz.1 hz.2⟩

private theorem meet {X Y : Finset Space} (hx : X ∈ disk) (hy : Y ∈ disk) : Fits X Y := by
  have top {Z : Finset Space} (hz : Z ∈ disk) : Fits {a,b,c} Z :=
    facet_fit (score 1 1 1) (by norm_num [a,b,c,score_eval])
      (by norm_num [region,p,a,b,c,r,s,t,score_eval]) (subset_region hz)
  have bottom {Z : Finset Space} (hz : Z ∈ disk) : Fits {a,b,r} Z :=
    facet_fit (score 1 1 (2/3)) (by norm_num [a,b,r,score_eval])
      (by norm_num [region,p,a,b,c,r,s,t,score_eval]) (subset_region hz)
  rcases disk_cases.mp hx with e | e | e
  · rw [e]; exact top hy
  · rw [e]; exact bottom hy
  rcases disk_cases.mp hy with f | f | f
  · rw [f]; exact (top hx).symm
  · rw [f]; exact (bottom hx).symm
  rcases e with rfl | rfl <;> rcases f with rfl | rfl
  · simp [Fits]
  · exact same_facet.symm
  · exact same_facet
  · simp [Fits]

theorem surface : FarSurface p rows disk :=
  ⟨by simp [region], ⟨{a,b,c},disk_cases.mpr (.inl rfl)⟩,
    fun _ h => ⟨disk_size h,subset_region h⟩,fun _ h => support h,
    cover,fun _ h _ g => meet h g⟩

#print axioms surface

end PolytopeGeometry.MarkedFlip.Check.Mixed
