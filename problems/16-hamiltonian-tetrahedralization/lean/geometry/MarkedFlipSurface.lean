import MarkedFlipPath
import SurfaceCone

/-!
Start on the two-dimensional supported surface. No order is required
on the set of all its triangles. Only the visited triangles come in
order, and the free-side tests use one common projection. The cone mesh
and both cases of the exchanges are consequences of these inputs.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {A : Finset Space} {p : Space} {R : HullRows A ι}
    {T : Set (Finset Space)} {X Y : Finset Space} {k m : ℕ}

/-- A triangulation of all supported faces missing the apex.
Only the surface triangles are required to meet face-to-face. -/
structure FarSurface (p : Space) (R : HullRows A ι) (T : Set (Finset Space)) : Prop where
  apex : p ∈ A
  nonempty : T.Nonempty
  triangles : ∀ X ∈ T, X.card = 3 ∧ X ⊆ A
  support : ∀ X ∈ T, ∃ i, R.h i p < R.b i ∧
    (∀ x ∈ X, R.h i x = R.b i) ∧
    {x | R.h i x = R.b i} ⊆ (affineSpan ℝ (X : Set Space) : Set Space)
  cover : ∀ i, R.h i p < R.b i → ∀ x ∈ convexHull ℝ (A : Set Space),
    R.h i x = R.b i → ∃ X ∈ T, x ∈ convexHull ℝ (X : Set Space)
  meet : ∀ X ∈ T, ∀ Y ∈ T, Fits X Y

theorem FarSurface.off (base : FarSurface p R T) (hx : X ∈ T) : p ∉ X := by
  obtain ⟨i,lt,tight,_⟩ := base.support X hx
  exact fun mem => lt.ne (tight p mem)

theorem FarSurface.erase (base : FarSurface p R T) (hx : X ∈ T) (hy : Y ∈ T)
    (eq : insert p X = insert p Y) : X = Y := by
  simpa [base.off hx, base.off hy] using congrArg (fun W : Finset Space => W.erase p) eq

private theorem FarSurface.nonempty_triangle (base : FarSurface p R T) (hx : X ∈ T) :
    (X : Set Space).Nonempty :=
  Finset.card_pos.mp (by rw [(base.triangles X hx).1]; decide)

/-- The three-dimensional intersection identity follows from the
two supports and the two-dimensional intersection identity. -/
theorem FarSurface.cone_meet (base : FarSurface p R T) (hx : X ∈ T) (hy : Y ∈ T) :
    Fits (insert p X) (insert p Y) := by
  obtain ⟨i,hi,ti,_⟩ := base.support X hx
  obtain ⟨j,hj,tj,_⟩ := base.support Y hy
  have xi : convexHull ℝ (X : Set Space) ⊆ {x | R.h i x = R.b i} :=
    convexHull_min ti (convex_hyperplane (R.h i).isLinear (R.b i))
  have yj : convexHull ℝ (Y : Set Space) ⊆ {y | R.h j y = R.b j} :=
    convexHull_min tj (convex_hyperplane (R.h j).isLinear (R.b j))
  have common : insert p (X : Set Space) ∩ insert p (Y : Set Space) =
      insert p ((X : Set Space) ∩ (Y : Set Space)) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_insert_iff]
    tauto
  unfold Fits
  rw [Finset.coe_insert,Finset.coe_insert,common]
  refine supported_meet (R.h i) (R.h j) (base.nonempty_triangle hx)
    (base.nonempty_triangle hy) ?_ ?_ ?_ (base.meet X hx Y hy)
  · intro x h
    exact hi.trans_eq (show R.h i x = R.b i from xi h).symm
  · intro y h
    exact hj.trans_eq (show R.h j y = R.b j from yj h).symm
  · intro x h y g
    have ax := convexHull_mono (Finset.coe_subset.mpr (base.triangles X hx).2) h
    have ay := convexHull_mono (Finset.coe_subset.mpr (base.triangles Y hy).2) g
    rw [show R.h i x = R.b i from xi h,show R.h j y = R.b j from yj g]
    exact ⟨(R.describes y).mp ay i,(R.describes x).mp ax j⟩

/-- The far-surface hypotheses supply every old mesh condition.
This uses the project's support-ray exit theorem and cone span lemma. -/
theorem FarSurface.cones [Fintype ι] (base : FarSurface p R T) :
    ConeMesh p A ((fun X : Finset Space => insert p X) '' T) := by
  constructor
  · rintro _ ⟨X,hx,rfl⟩
    obtain ⟨i,lt,tight,plane⟩ := base.support X hx
    refine ⟨by simp [base.off hx,(base.triangles X hx).1],
      Finset.insert_subset_iff.mpr ⟨base.apex,(base.triangles X hx).2⟩,?_,Finset.mem_insert_self _ _⟩
    rw [Finset.coe_insert]
    exact cone_span (R.h i) (R.b i) lt.ne (base.nonempty_triangle hx) tight plane
  · intro x hx
    by_cases same : x = p
    · subst x
      obtain ⟨X,hX⟩ := base.nonempty
      exact ⟨insert p X,⟨X,hX,rfl⟩,subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨i,y,off,inside,tight,seg⟩ := supported_exit R base.apex hx same
    obtain ⟨X,hX,hy⟩ := base.cover i off y inside tight
    refine ⟨insert p X,⟨X,hX,rfl⟩,?_⟩
    rw [Finset.coe_insert]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_insert p _))
      (convexHull_mono (Set.subset_insert p _) hy) seg
  · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
    exact base.cone_meet hx hy
  · rintro _ ⟨X,hx,rfl⟩
    obtain ⟨i,off,tight,_⟩ := base.support X hx
    refine ⟨R.h i,R.b i,off,?_,?_⟩
    · intro x h ne
      exact tight x ((Finset.mem_insert.mp h).resolve_left ne)
    · exact fun x h => (R.describes x).mp (subset_convexHull ℝ _ h) i

def coned (p : Space) (H : Fin k → Finset Space) : Fin k → Finset Space :=
  fun i => insert p (H i)

/-- The crossing test is entirely on the common projected picture. -/
def CrossIn (project : Space → Space) (X Y : Finset Space) : Prop :=
  ∃ a b c d, X = {a,b,c} ∧ Y = {a,b,d} ∧
    (openSegment ℝ (project a) (project b) ∩ openSegment ℝ (project c) (project d)).Nonempty

theorem FarSurface.free_pair (base : FarSurface p R T) (hx : X ∈ T) (hy : Y ∈ T)
    {project : Space → Space} (rays : ∀ v ∈ A, v ≠ p → ∃ u : ℝ, 0 < u ∧ project v = rayPoint p v u)
    (cross : CrossIn project X Y) : FreePair p (insert p X) (insert p Y) := by
  have ray (Z : Finset Space) (hz : Z ∈ T) (v : Space) (hv : v ∈ Z) :=
    rays v ((base.triangles Z hz).2 hv) (fun e => base.off hz (e ▸ hv))
  obtain ⟨a,b,c,d,rfl,rfl,h⟩ := cross
  obtain ⟨sa,ha,ea⟩ := ray _ hx a (by simp)
  obtain ⟨sb,hb,eb⟩ := ray _ hx b (by simp)
  obtain ⟨sc,hc,ec⟩ := ray _ hx c (by simp)
  obtain ⟨sd,hd,ed⟩ := ray _ hy d (by simp)
  rw [ea,eb,ec,ed] at h
  exact ⟨a,b,c,d,rfl,rfl,sa,sb,sc,sd,ha,hb,hc,hd,h⟩

theorem FarSurface.turn (base : FarSurface p R T) (hx : X ∈ T)
    {E F : Finset Space} (entry : E.card = 2 ∧ E ⊆ X)
    (exit : F.card = 2 ∧ F ⊆ X) (diff : E ≠ F) :
    Lateral p (insert p X) (insert p E) ∧ Lateral p (insert p X) (insert p F) ∧
      insert p E ≠ insert p F := by
  have left : p ∉ E := fun h => base.off hx (entry.2 h)
  have right : p ∉ F := fun h => base.off hx (exit.2 h)
  refine ⟨⟨by simp [left,entry.1],Finset.insert_subset_insert _ entry.2,Finset.mem_insert_self _ _⟩,
    ⟨by simp [right,exit.1],Finset.insert_subset_insert _ exit.2,Finset.mem_insert_self _ _⟩,?_⟩
  intro e
  exact diff (by simpa [left,right] using congrArg (fun W : Finset Space => W.erase p) e)

/-- Marked traversal using only the base triangles H (visited in order)
and D (omitted), their side incidences and the projected free sides.
There are no hypotheses about tetrahedron volumes or solid intersections. -/
theorem from_surface [Fintype ι] (a b c : Space) {H : Fin k → Finset Space}
    {D : Fin m → Finset Space} (base : FarSurface p R (oldCells H D))
    (positive : 0 < k) (hosts : Function.Injective H) (missed : Function.Injective D)
    (separate : ∀ j i, D j ≠ H i) (edges : Fin (k+1) → Finset Space)
    (steps : ∀ i : Fin k, ((edges i.castSucc).card = 2 ∧ edges i.castSucc ⊆ H i) ∧
      ((edges i.succ).card = 2 ∧ edges i.succ ⊆ H i) ∧ edges i.castSucc ≠ edges i.succ)
    (first : edges 0 = {a,c}) (last : edges (Fin.last k) = {b,c})
    (rimA : BoundaryMark A {p,a,c}) (rimB : BoundaryMark A {p,b,c})
    (project : Space → Space) (rays : ∀ v ∈ A, v ≠ p → ∃ u : ℝ, 0 < u ∧ project v = rayPoint p v u)
    (free : ∀ j, ∃ i, CrossIn project (H i) (D j)) :
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh A t ∧ k + m ≤ n ∧ n ≤ k + m + m ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ t j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ t j) := by
  have ch : Function.Injective (coned p H) := by
    intro i j h
    exact hosts (base.erase (host_mem H D i) (host_mem H D j) h)
  have cd : Function.Injective (coned p D) := by
    intro i j h
    exact missed (base.erase (omission_mem H D i) (omission_mem H D j) h)
  have distinct (j i) : coned p D j ≠ coned p H i := fun h =>
    separate j i (base.erase (omission_mem H D j) (host_mem H D i) h)
  have all : oldCells (coned p H) (coned p D) =
      (fun X : Finset Space => insert p X) '' oldCells H D := by
    rw [oldCells,oldCells,Set.image_union,← Set.range_comp,← Set.range_comp]
    rfl
  have cone : ConeMesh p A (oldCells (coned p H) (coned p D)) := by
    rw [all]
    exact base.cones
  refine marked_case a b c cone positive ch cd distinct (coned p edges) ?_ ?_ ?_ rimA rimB ?_
  · intro i
    exact base.turn (host_mem H D i) (steps i).1 (steps i).2.1 (steps i).2.2
  · exact congrArg (fun Z : Finset Space => insert p Z) first
  · exact congrArg (fun Z : Finset Space => insert p Z) last
  · intro j
    obtain ⟨i,cross⟩ := free j
    exact ⟨i,base.free_pair (host_mem H D i) (omission_mem H D j) rays cross⟩

#print axioms FarSurface.cones
#print axioms from_surface

end PolytopeGeometry.MarkedFlip
